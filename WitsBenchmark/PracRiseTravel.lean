/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCover
public import WitsBenchmark.PracRoad000_M


















public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracTraceShift_M
public import WitsBenchmark.PracCost_M





public import Wits.Benchmark

public import WitsBenchmark.PracWayHeight

public import WitsBenchmark.PracVol

/- Source module: PracWayReduce -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
def target (n : ℕ) (k p d : ℝ) := if n=0 then k*d else p

theorem way_near {r k s : ℕ} (hw : Window v x) (hn : n ≠ 2)
    (hs : pos (waySum v n r k s) = true)
    (hf : ∀ z, minA v ≤ shiftDen (disp v x) 1 0 (param v) (slope v) z) :
    ∃ I, SquareTest (shiftDen (disp v x) 1 0 (param v) (slope v)) (shiftNum (disp v x) 1 0 (slope v)) I ∧
      target n (num k) (num s) (disp v x) <
        firstTravel (disp v x) (slope v) 1.5 (param v) (num r) I := by
  let d := disp v x
  let V := 2*d-param v*num r + 0.08*(d+1.5*(1-slope v)-target n (num k) (num s) d)
  have hm : Measurable (shiftDen d 1 0 (param v) (slope v)) := by
    unfold shiftDen likelihood
    fun_prop
  have hN : Measurable (shiftNum d 1 0 (slope v)) := by
    unfold shiftNum likelihood
    fun_prop
  have hg : ev x 0 (if n=0 then val k*arg v else val s) = target n (num k) (num s) d := by
    unfold target
    split
    · rw [q_mul,q_val,q_arg];rfl
    rw [q_val];rfl
  simp only [waySum,if_neg hn] at hs
  have h := from_kernel (V:=V) (α:=1) (rev:=false) hw (by norm_num) hm hN hf
    (fun z => by rw [q_val,one_mul];rfl)
    (by
      simp only [q_mul,q_add,q_dbl,q_sub,hg,q_unity,q_val,q_arg]
      unfold V d param minA slope num
      norm_num)
    (fun z => by
      simp only [q_val,q_sub,q_mul,ev_var,q_arg]
      unfold mu shiftDen d param slope num
      simp only [Bool.false_eq_true,if_false]
      ring)
    (fun z => by
      simp only [q_add,ev_var,q_neg,q_mul,q_val,q_arg,q_sub,q_unity]
      unfold mu shiftNum d slope num
      simp only [Bool.false_eq_true,if_false]
      ring) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,hi,?_⟩
  unfold V d at hlt
  unfold firstTravel
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by norm_num)]
  linarith only [hlt]

theorem way_mid_raw {r s : ℕ} (hw : Window v x) (hd : 0 < disp v x)
    (hs : pos (fastTotal v false (val v.base) (val v.ell-val v.tilt*varZ)
      (arg v*(val v.ell-val v.tilt*varZ)+val v.tilt) unity (constQ 0)
      (val v.base*(val v.ell*sqr (arg v)+dbl (arg v*val v.tilt)-(val v.ell+unity)*val r+
        val 80000*(divideQ (sqr (arg v)) 1+val 1500000*(arg v-val v.tilt)-arg v*val s)))) = true)
    (hf : ∀ z, minA v ≤ effortDen (disp v x) (param v) (slope v) z) :
    ∃ I, SquareTest (effortDen (disp v x) (param v) (slope v)) (effortNum (disp v x) (param v) (slope v)) I ∧
      num s < secondTravel (disp v x) (slope v) 1.5 (param v) (num r) I := by
  let d := disp v x
  let V := param v*d^2+2*(d*slope v)-(param v+1)*num r +
    0.08*(d^2/2+1.5*(d-slope v)-d*num s)
  have hm : Measurable (effortDen d (param v) (slope v)) := by unfold effortDen likelihood;fun_prop
  have hn : Measurable (effortNum d (param v) (slope v)) := by unfold effortNum;fun_prop
  have h := from_kernel (V:=V) (α:=1) (rev:=false) hw (by norm_num) hm hn hf
    (fun z => by rw [q_val,one_mul];rfl)
    (by
      simp only [q_mul,q_add,q_dbl,q_sqr,q_sub,q_unity,q_val,q_arg,ev_div]
      unfold V d param minA slope num
      norm_num)
    (fun z => by
      simp only [q_val,q_sub,q_mul,ev_var,q_unity]
      unfold mu effortDen d param slope num
      simp only [Bool.false_eq_true,if_false]
      ring)
    (fun z => by
      simp only [q_add,ev_var,q_mul,q_val,q_arg,q_sub,ev_const]
      unfold effortNum d param slope num
      norm_num) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,hi,?_⟩
  unfold V d at hlt
  unfold secondTravel
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
  have hj : slope v / disp v x * disp v x = slope v := div_mul_cancel₀ _ hd.ne'
  linarith only [hlt,hj]

theorem way_mid {r k s : ℕ} (hw : Window v x) (hd : 0 < disp v x)
    (hs : pos (waySum v 2 r k s) = true)
    (hf : ∀ z, minA v ≤ effortDen (disp v x) (param v) (slope v) z) :
    ∃ I, SquareTest (effortDen (disp v x) (param v) (slope v)) (effortNum (disp v x) (param v) (slope v)) I ∧
      num s < secondTravel (disp v x) (slope v) 1.5 (param v) (num r) I := by
  have he : waySum v 2 r k s = fastTotal v false (val v.base) (val v.ell-val v.tilt*varZ)
      (arg v*(val v.ell-val v.tilt*varZ)+val v.tilt) unity (constQ 0)
      (val v.base*(val v.ell*sqr (arg v)+dbl (arg v*val v.tilt)-(val v.ell+unity)*val r+
        val 80000*(divideQ (sqr (arg v)) 1+val 1500000*(arg v-val v.tilt)-arg v*val s))) := by
    unfold waySum
    dsimp only
    rw [if_pos rfl]
  rw [he] at hs
  exact way_mid_raw (r:=r) (s:=s) hw hd hs hf

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracWayFloor_M -/
@[expose] public section

/-! ### PracWayFloor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
theorem small_offset (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1)
    (he : exp (d^2/2) ≤ u) (hu : u ≤ t*(1+d)) (h0 : 0 ≤ l-t*d-c)
    (h1 : u-t ≤ l-t*d-c) (z : ℝ) : c ≤ shiftDen d 1 0 l t z := by
  have h2 : likelihood d z = exp (d^2/2)*exp (d*(z-d)) := by
    rw [likelihood,← Real.exp_add]
    ring_nf
  have h3 : shiftDen d 1 0 l t z = (l-t*d)+(z-d)*(likelihood d z-t) := by
    unfold shiftDen
    ring
  rw [h3]
  rcases le_total d z with h|h
  · have h4 : t ≤ likelihood d z := ht.2.trans (Real.one_le_exp
      (by nlinarith only [mul_le_mul_of_nonneg_left h hd.le,sq_nonneg d] :
        0 ≤ d*z-d^2/2))
    linarith only [h0,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h4)]
  rcases le_total (z-d) (-1) with hy|hy
  · have h4 : likelihood d z ≤ t := by
      rw [h2]
      have h5 : (1+d)*exp (d*(z-d)) ≤ 1 := by
        apply le_trans _ (show exp d*exp (d*(z-d)) ≤ 1 by
          rw [← Real.exp_add,Real.exp_le_one_iff]
          linarith only [mul_le_mul_of_nonneg_left hy hd.le])
        exact mul_le_mul_of_nonneg_right (by rw [add_comm];exact Real.add_one_le_exp d)
          (Real.exp_pos _).le
      apply le_trans (mul_le_mul_of_nonneg_right (he.trans hu) (Real.exp_pos _).le)
      rw [mul_assoc]
      exact mul_le_of_le_one_right ht.1 h5
    linarith only [h0,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr h4)]
  have h4 : likelihood d z ≤ u := by
    rw [h2]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)))).trans he

  have h6 : t ≤ u := ht.2.trans ((Real.one_le_exp (by positivity)).trans he)
  linarith only [h1,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h6),
    mul_le_mul_of_nonpos_left h4 (sub_nonpos.mpr h)]

theorem effort_bound (ht : 0 ≤ t) (htu : t ≤ d)
    (h : c ≤ l-t*d) (z : ℝ) : c ≤ effortDen d l t z := by
  unfold effortDen
  rcases le_total z d with hh|hh
  · linarith only [h,mul_le_mul_of_nonneg_left hh ht,
      show 0 < likelihood d z from Real.exp_pos _]
  have h1 : 1+d*(z-d) ≤ likelihood d z := by
    unfold likelihood
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [sq_nonneg d]
  linarith only [h,h1,mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hh)]

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayWindow -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
theorem way_window (hf : wayGuard v n = true) (hd : d ∈ Icc (lo v) (hi v)) :
    0 < d ∧ slope v ∈ Icc (0:ℝ) 1 ∧ (∃ x, Window v x ∧ disp v x = d) ∧
      wayFloor v n = true := by
  simp only [wayGuard,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hl,hp,hb,hu⟩,he⟩,⟨hn,ht⟩,hs⟩ := hf
  have hu' : (4:ℝ)*v.right^2 < 4000000000000+((v.left:ℝ)+v.right)^2 := by exact_mod_cast hu
  have h0 : 0 < lo v := by unfold lo;positivity
  have h1 : slope v ∈ Icc (0:ℝ) 1 := by
    unfold slope num
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast ht)⟩
  refine ⟨h0.trans_le hd.1,h1,?_,hs⟩
  have hc : Continuous (disp v) := (pe_cont (delta v)).div_const _
  have h2 : disp v (-1) = lo v ∧ disp v 1 = hi v := by
    simp only [disp,lo,hi,delta,pe,Int.ofNat_eq_natCast,Int.cast_natCast,
      Nat.cast_add,Nat.cast_sub hl.le,Int.cast_add,Int.cast_sub]
    constructor <;> ring
  rw [← h2.1,← h2.2] at hd
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn hd
  rw [h2.1,h2.2] at hd
  refine ⟨x,⟨abs_le.mpr hx,?_,middle_upper _ he,?_,?_⟩,rfl⟩
  · have h3 := pow_le_pow_left₀ (h0.le.trans hd.1) hd.2 2
    unfold hi at h3
    unfold center
    linarith only [hu',h3]
  · unfold minA num;positivity
  unfold param num;positivity

end Wits.Gaussian.Local.Low.Probe
end
end
end

/- Source module: PracWayPositive -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
def tiltNeed (n : ℕ) (d : ℝ) := if n=0 then 0.28*d else 0.65

theorem e_positive (hs : wayFloor v 2 = true) (hd : d ∈ Icc (lo v) (hi v))
    (ht : slope v ∈ Icc (0:ℝ) 1) (hp : 0 < d) :
    slope v ≤ 0.35*d ∧ ∀ z, minA v ≤ effortDen d (param v) (slope v) z := by
  simp only [wayFloor,ite_true,Bool.and_eq_true] at hs
  have he := pos_eval hs.1 (x:=0) (by norm_num) 0
  have hn := pos_eval hs.2 (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val] at he hn
  have h1 : slope v ≤ 0.35*d := by
    norm_num at hn
    have h2 := hd.1
    unfold lo at h2
    unfold slope num
    linarith only [h2,hn]
  change 0 < param v-slope v*hi v-minA v at he
  exact ⟨h1,effort_bound ht.1 (by linarith only [hp,h1])
    (by linarith only [he,mul_le_mul_of_nonneg_left hd.2 ht.1])⟩

theorem s_positive (hs : wayFloor v n = true) (hmode : n ≠ 2)
    (hd : d ∈ Icc (lo v) (hi v)) (ht : slope v ∈ Icc (0:ℝ) 1) (hp : 0 < d) :
    tiltNeed n d ≤ 1-slope v ∧ ∀ z, minA v ≤ shiftDen d 1 0 (param v) (slope v) z := by
  simp only [wayFloor,if_neg hmode,Bool.and_eq_true] at hs
  obtain ⟨⟨he,hc⟩,hn⟩ := hs
  constructor
  · unfold tiltNeed
    split at hn
    · rename_i h
      have h1 := pos_eval hn (x:=0) (by norm_num) 0
      simp only [q_sub,q_mul,q_val,q_unity] at h1
      norm_num at h1
      rw [if_pos h]
      have h2 := hd.2
      unfold hi at h2
      unfold slope num
      linarith only [h1,h2]
    rename_i h
    have h1 := pos_eval hn (x:=0) (by norm_num) 0
    simp only [q_sub,q_val,q_unity] at h1
    norm_num at h1
    rw [if_neg h]
    unfold slope num
    linarith only [h1]
  have he' : exp (d^2/2) ≤ (v.expTop:ℝ)/10^9 :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hp.le hd.2 2) (by norm_num))).trans (top_upper v he)
  have h1 : param v-slope v*hi v-minA v ≤ param v-slope v*d-minA v :=
    by linarith only [mul_le_mul_of_nonneg_left hd.2 ht.1]
  split at hc <;> simp only [Bool.and_eq_true] at hc
  · have hr := pos_eval hc.1 (x:=0) (by norm_num) 0
    have hu := pos_eval hc.2 (x:=0) (by norm_num) 0
    simp only [q_sub,q_mul,q_val,q_wide] at hr hu
    change 0 < param v-slope v*hi v-minA v at hr
    have ht' : 0.37*(1*((v.expTop:ℝ)/10^9)-slope v) ≤ d*(param v-slope v*d-minA v) := by
      apply le_trans _ (mul_le_mul hd.1 h1 hr.le hp.le)
      unfold lo param slope hi minA num
      norm_num at hu
      linarith only [hu]
    simpa only [sub_self,zero_div] using offset_safe hp (by norm_num : (1:ℝ) ∈ Icc 0 1)
      ht he' (hr.le.trans h1) ht'
  have hr := pos_eval hc.1.1 (x:=0) (by norm_num) 0
  have hu := pos_eval hc.1.2 (x:=0) (by norm_num) 0
  have hv := pos_eval hc.2 (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val,q_wide,q_add,q_unity] at hr hu hv
  change 0 < param v-slope v*hi v-minA v at hr
  apply small_offset hp ht he' _ (hr.le.trans h1)
  · apply le_trans _ h1
    unfold param slope hi minA num
    linarith only [hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hd.1 1) ht.1)
  exact (sub_pos.mp hu).le

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracRoad016_M -/
@[expose] public section

/-! ### PracRoad016 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData16 : Data := ⟨1260000,1325000,2454000,0,0,1747580,[38289702064057916488914360878975942656, 70757278429462045593648082751986860032, 4137159980238594325003784116919861248, -6168775100326445035379196266203316224, 679709780195235070859996622275739648],5315125083,2405631684⟩
theorem roadChecked16 : wayTest roadData16 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad017 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData17 : Data := ⟨1325000,1390000,2506000,0,0,1772266,[14996852516751164013496813066062397440, 71911969189104878882757164615656800256, 22074783411951548436616999948087459840, -10312751435873886748740531425351041024, -879794057219561227927973918863785984, 584398222370097734699284624943611904, -48188217673078002884506608405053440],6314235486,2627545221⟩
theorem roadChecked17 : wayTest roadData17 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad018 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData18 : Data := ⟨1390000,1430000,2548000,0,0,1807996,[689397552431092410226991514173571072, 64879189311543689173163360756640514048, 38614840838265471722860603059239649280, -10014466336275705477483376708067262464, -4315608205924149099181916392691597312, 1140317947956921543677404463786622976, 91981385956178650112614252096258048, -41444781771595869560219761639424000, 2728052436179233711247488981139456],7301651730,2779997540⟩
theorem roadChecked18 : wayTest roadData18 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad019 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData19 : Data := ⟨1430000,1450000,2572000,0,0,1831678,[2382304641373433933184062218913710080, 66577673519527248152726395105310670848, 38189859645214813283113326809844809728, -10184540568267200921801410026034692096, -4164468560328315933936322314812522496, 1120804327857009798695255605227028480, 84341807134444643654546846530928640, -39324300967336664324736737490239488, 2586831585807426486192248497111040],7953409407,2861225552⟩
theorem roadChecked19 : wayTest roadData19 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad020 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData20 : Data := ⟨1450000,1470000,2588000,0,0,1836256,[-16788226427257623931826365878440558592, 39357181863945945549181705070699347968, 61478514070690505296728166961824923648, 2614882533146726564341013035352064000, -12852604644020403472114898719043747840, 46786317473628069263518506581753856, 1207531622216060237896194101855911936, -95308285504944169019522461670047744, -46618312215821674920306998679437312, 6758662645156070410285239888773120, 429781520029875935810274640003072, -123108098727953552962077344137216, 5819020309733486165309578543104],8428347886,2946005111⟩
theorem roadChecked20 : wayTest roadData20 1 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracRoad021 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def roadData21 : Data := ⟨1470000,1550000,1409000,393800,0,798606,[138541145888356245516477026811894562816, -56268010025007022509528126472358723584, -13685250680422463084819741286168788992, 6678422887245019756394370982637207552, 450487058178079185577917476686004224, -346397948534207751112637229826048000, 28932479697103736128860596989853696],9777667971,3324269931⟩
theorem roadChecked21 : wayTest roadData21 2 = true := by decide +kernel
end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracWayBundle -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {ρ L : ℝ} {j : ℕ}

def WayCover (mode i j : ℕ) :=
  ∀ d ∈ Icc (num i) (num j), ∃ v : Data, d ∈ Icc (lo v) (hi v) ∧ wayTest v mode = true

theorem way_direct (h : wayTest v n = true) : WayCover n v.left v.right :=
  fun _ hd => ⟨v,hd,h⟩

theorem way_unite {k : ℕ} (h : WayCover n i j) (g : WayCover n j k) : WayCover n i k := by
  intro d hd
  rcases le_total d (num j) with hl|hl
  · exact h _ ⟨hd.1,hl⟩
  exact g _ ⟨hl,hd.2⟩

theorem road0 : WayCover 0 60000 900000 :=
  (way_unite (i:=60000) (n:=0) (j:=215000) (k:=900000) (way_unite (i:=60000) (n:=0) (j:=100000) (k:=215000) (way_unite (i:=60000) (n:=0) (j:=70000) (k:=100000) (way_direct (v:=roadData0) (n:=0) roadChecked0)
      (way_unite (i:=70000) (n:=0) (j:=80000) (k:=100000) (way_direct (v:=roadData1) (n:=0) roadChecked1)
      (way_direct (v:=roadData2) (n:=0) roadChecked2)))
      (way_unite (i:=100000) (n:=0) (j:=150000) (k:=215000) (way_unite (i:=100000) (n:=0) (j:=125000) (k:=150000) (way_direct (v:=roadData3) (n:=0) roadChecked3)
      (way_direct (v:=roadData4) (n:=0) roadChecked4))
      (way_unite (i:=150000) (n:=0) (j:=182500) (k:=215000) (way_direct (v:=roadData5) (n:=0) roadChecked5)
      (way_direct (v:=roadData6) (n:=0) roadChecked6))))
      (way_unite (i:=215000) (n:=0) (j:=450000) (k:=900000) (way_unite (i:=215000) (n:=0) (j:=280000) (k:=450000) (way_direct (v:=roadData7) (n:=0) roadChecked7)
      (way_unite (i:=280000) (n:=0) (j:=365000) (k:=450000) (way_direct (v:=roadData8) (n:=0) roadChecked8)
      (way_direct (v:=roadData9) (n:=0) roadChecked9)))
      (way_unite (i:=450000) (n:=0) (j:=650000) (k:=900000) (way_unite (i:=450000) (n:=0) (j:=550000) (k:=650000) (way_direct (v:=roadData10) (n:=0) roadChecked10)
      (way_direct (v:=roadData11) (n:=0) roadChecked11))
      (way_unite (i:=650000) (n:=0) (j:=775000) (k:=900000) (way_direct (v:=roadData12) (n:=0) roadChecked12)
      (way_direct (v:=roadData13) (n:=0) roadChecked13)))))

theorem road1 : WayCover 1 900000 1470000 :=
  (way_unite (i:=900000) (n:=1) (j:=1325000) (k:=1470000) (way_unite (i:=900000) (n:=1) (j:=1100000) (k:=1325000) (way_direct (v:=roadData14) (n:=1) roadChecked14)
      (way_unite (i:=1100000) (n:=1) (j:=1260000) (k:=1325000) (way_direct (v:=roadData15) (n:=1) roadChecked15)
      (way_direct (v:=roadData16) (n:=1) roadChecked16)))
      (way_unite (i:=1325000) (n:=1) (j:=1430000) (k:=1470000) (way_unite (i:=1325000) (n:=1) (j:=1390000) (k:=1430000) (way_direct (v:=roadData17) (n:=1) roadChecked17)
      (way_direct (v:=roadData18) (n:=1) roadChecked18))
      (way_unite (i:=1430000) (n:=1) (j:=1450000) (k:=1470000) (way_direct (v:=roadData19) (n:=1) roadChecked19)
      (way_direct (v:=roadData20) (n:=1) roadChecked20))))

theorem road2 : WayCover 2 1470000 1550000 :=
  (way_direct (v:=roadData21) (n:=2) roadChecked21)

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracWayJoin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {ρ K L J : ℝ} {j : ℕ}
theorem way_row (hb : TravelSpec ρ K L J) (ht : wayTest v n = true) :
    wayGuard v n = true ∧ ∃ r k s, ρ=num r ∧ K=num k ∧ L=num s ∧ pos (waySum v n r k s) = true := by
  simp only [wayTest,Bool.and_eq_true] at ht
  refine ⟨ht.1.1,?_⟩
  rcases hb with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩
  · exact ⟨240000,4800000,4350000,by norm_num [num],by norm_num [num],by norm_num [num],ht.1.2⟩
  exact ⟨270000,3550000,3320000,by norm_num [num],by norm_num [num],by norm_num [num],ht.2⟩

def TestA (ρ K L d : ℝ) := ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ 1 ∧
    SquareTest (shiftDen d 1 0 ℓ θ) (shiftNum d 1 0 θ) c ∧
      ∀ e : ℝ, 0 ≤ e → min ((K+0.28*e)*d) (L+0.65*e) ≤ firstTravel d θ (1.5+e) ℓ ρ c

theorem way_first (hb : TravelSpec ρ K L J) (hc : WayCover n i j) (hn : n ≠ 2)
    (hd : d ∈ Icc (num i) (num j)) : TestA ρ K L d := by
  obtain ⟨v,hv,hf⟩ := hc _ hd
  obtain ⟨hg,r,k,s,rfl,rfl,rfl,ht⟩ := way_row hb hf
  obtain ⟨hp,hs,⟨x,hw,rfl⟩,hh⟩ := way_window hg hv
  obtain ⟨hu,hf⟩ := s_positive hh hn hv hs hp
  obtain ⟨I,h1,h2⟩ := way_near hw hn ht hf
  refine ⟨param v,slope v,I,hw.param_pos.le,hs.2,h1,fun e he => ?_⟩
  unfold target at h2
  unfold tiltNeed at hu
  unfold firstTravel at h2 ⊢
  by_cases h : n=0
  · rw [if_pos h] at h2 hu
    apply le_trans (min_le_left _ _)
    linarith only [h2,mul_le_mul_of_nonneg_right hu he]
  rw [if_neg h] at h2 hu
  apply le_trans (min_le_right _ _)
  linarith only [h2,mul_le_mul_of_nonneg_right hu he]

theorem way_interval (hb : TravelSpec ρ K L J) (hd : d ∈ Icc (0.06:ℝ) 1.47) :
    TestA ρ K L d := by
  rcases le_total d 0.90 with hu|hu
  · apply way_first hb road0 (by decide)
    norm_num [num]; constructor <;> linarith only [hd.1,hu]
  apply way_first hb road1 (by decide)
  norm_num [num]; constructor <;> linarith only [hu,hd.2]

theorem way_second (hb : TravelSpec ρ K L J) (hd : d ∈ Icc (1.47:ℝ) 1.55) :
    ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ d ∧ SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c ∧
      ∀ e : ℝ, 0 ≤ e → L+0.65*e ≤ secondTravel d θ (1.5+e) ℓ ρ c := by
  obtain ⟨v,hv,hf⟩ := road2 d (by norm_num [num];constructor <;> linarith only [hd.1,hd.2])
  obtain ⟨hg,r,k,s,rfl,rfl,rfl,ht⟩ := way_row hb hf
  obtain ⟨hp,hs,⟨x,hw,rfl⟩,hh⟩ := way_window hg hv
  obtain ⟨hu,hf⟩ := e_positive hh hv hs hp
  obtain ⟨I,h1,h2⟩ := way_mid hw hp ht hf
  refine ⟨param v,slope v,I,hw.param_pos.le,by linarith only [hp,hu],h1,fun e he => ?_⟩
  have h3 : slope v / disp v x ≤ 0.35 := (div_le_iff₀ hp).mpr hu
  unfold secondTravel at h2 ⊢
  linarith only [h2,mul_le_mul_of_nonneg_right h3 he]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracWayArc -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {L U K F J u r s : ℝ} {h : ℝ → ℝ}
def Arc (L U K F : ℝ) :=
  ∃ l k w D H c : ℝ, 0 < l ∧ 0 < 2*k-1 ∧ D^2 ≤ 2*k-1 ∧ 0 ≤ H ∧
    0 ≤ L ∧ F ≤ K ∧ 0.03*(1+l) ≤ 0.08*(K-F)*L ∧
    ((c=L ∧ K-1.5 ≤ L) ∨ (c=U ∧ U ≤ K-1.5) ∨ c=K-1.5) ∧
    0.24*(1+l)+0.04*c*(2*(K-1.5)-c) ≤ H ∧
    EdgeOK k l w H D (L^2) ∧ EdgeOK k l w H D (U^2)

theorem path_arc {B ρ : ℝ} (ha : Arc L U K F)
    (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hd : d ∈ Icc L U) (hh : (ρ=0.24 ∧ J=K) ∨ (ρ=0.27 ∧ J=F))
    (hr : R h u ≤ ρ) (hp : Opt 0.04 (R h) (r+s) (u+d))
    (he : 1.5+e ≤ u-r) (hn : 0 < d) : J+e < s := by
  obtain ⟨l,k,w,D,H,c,hl,hk,hD,hH,hL,hF,hK,hc',h₁,h₂,h₃⟩ := ha
  have h4 : H < l*R h u + R h (u+d) := by
    apply by_edges hc hb hg hl hk hH (Real.le_sqrt_of_sq_le hD) h₂ h₃
    · rw [add_sub_cancel_left]
      exact pow_le_pow_left₀ hL hd.1 2
    rw [add_sub_cancel_left]
    exact pow_le_pow_left₀ hn.le hd.2 2
  have h5 : d*(2*(K-1.5)-d) ≤ c*(2*(K-1.5)-c) := by
    rcases hc' with ⟨rfl,h⟩|⟨rfl,h⟩|rfl
    · linarith only [mul_nonneg (sub_nonneg.mpr hd.1)
        (by linarith only [hd.1,h] : 0 ≤ d+c-2*(K-1.5))]
    · linarith only [mul_nonneg (sub_nonneg.mpr hd.2)
        (by linarith only [hd.2,h] : 0 ≤ 2*(K-1.5)-d-c)]
    linarith only [sq_nonneg (d-(K-1.5))]
  have h6 : (1+l)*ρ+0.04*d*(2*(J-1.5)-d) ≤ H := by
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · linarith only [h₁,h5]
    linarith only [h₁,h5,hK,mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr hF)]
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [h4,h6,risk_travel hp,hr,mul_le_mul_of_nonneg_left hr hl.le,
    mul_le_mul_of_nonneg_left he hn.le]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracWayEdge0_M -/
@[expose] public section

/-! ### PracWayEdge0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc0 : Arc 1.55 1.748 4.35 3.32 := by
  refine ⟨1.6539,1.4504,0.5654,1.37869,0.91326,1.748,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc1 : Arc 1.748 3.32 4.35 3.32 := by
  refine ⟨2.6322,2.0957,0.5745,1.78644,1.19663,2.85,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayEdge1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc2 : Arc 3.32 3.4 4.35 3.32 := by
  refine ⟨2.0721,2.7541,0.5402,2.12325,1.05337,3.32,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc3 : Arc 3.4 4.072 3.34 2.96 := by
  refine ⟨1.1345,3.4265,0.5054,2.41929,0.55037,3.4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayEdge2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc4 : Arc 4.072 4.373 3.34 2.96 := by
  refine ⟨0.7659,3.7563,0.4898,2.55197,0.35997,4.072,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc5 : Arc 4.373 4.6 3.34 2.96 := by
  refine ⟨0.5409,4.0155,0.4782,2.6516,0.2486,4.373,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayEdge3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem arc6 : Arc 4.6 4.867 3.34 2.96 := by
  refine ⟨0.3393,4.3309,0.4649,2.76799,0.15216,4.6,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

theorem arc7 : Arc 4.867 5.4 3.34 2.96 := by
  refine ⟨0.1109,4.9917,0.4396,2.99723,0.03554,4.867,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply edge_cert <;> norm_num [ex] | norm_num

end Wits.Gaussian.Local.Low.Probe
end
end
end

/- Source module: PracWayComplete -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {ρ K L J s : ℝ}
theorem edge_a (hd : d ∈ Icc (1.55:ℝ) 3.4) :
    ∃ l r, d ∈ Icc l r ∧ Arc l r 4.35 3.32 := by
  rcases le_total d 1.748 with h|h
  · exact ⟨_,_,⟨hd.1,h⟩,arc0⟩
  rcases le_total d 3.32 with h1|h1
  · exact ⟨_,_,⟨h,h1⟩,arc1⟩
  exact ⟨_,_,⟨h1,hd.2⟩,arc2⟩

theorem edge_b (hd : d ∈ Icc (3.4:ℝ) 5.4) :
    ∃ l r, d ∈ Icc l r ∧ Arc l r 3.34 2.96 := by
  rcases le_total d 4.072 with h|h
  · exact ⟨_,_,⟨hd.1,h⟩,arc3⟩
  rcases le_total d 4.373 with h1|h1
  · exact ⟨_,_,⟨h,h1⟩,arc4⟩
  rcases le_total d 4.6 with h2|h2
  · exact ⟨_,_,⟨h1,h2⟩,arc5⟩
  rcases le_total d 4.867 with h3|h3
  · exact ⟨_,_,⟨h2,h3⟩,arc6⟩
  exact ⟨_,_,⟨h3,hd.2⟩,arc7⟩

open Parameters
theorem eq_S4_5 {T : ℝ → ℝ} {p : Parameters} (ht : T ∈ p.canonical)
    (hrow : TravelSpec ρ K L J) (ho : Opt 0.04 (R (p.fit T)) r u)
    (hp : Opt 0.04 (R (p.fit T)) (r+s) (u+d))
    (hr : R (p.fit T) u ≤ ρ) (hd : 1.5 ≤ u-r) :
    let e := min (u-r) 4.6-1.5
    (d ∈ Icc (0.06:ℝ) 1.47 → min ((K+0.28*e)*d) (L+0.65*e) ≤ s) ∧
    (d ∈ Icc (1.47:ℝ) 3.4 → L+0.65*e ≤ s) ∧
    (3.4 ≤ d → J+0.8*e ≤ s) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let e := min (u-r) 4.6-1.5
  have he : e ∈ Icc (0:ℝ) 3.1 :=
    ⟨sub_nonneg.mpr (le_min hd (by norm_num)),by unfold e;linarith only [min_le_right (u-r) (4.6:ℝ)]⟩
  have hD : 1.5+e ≤ u-r := by unfold e;linarith only [min_le_left (u-r) (4.6:ℝ)]
  have hg := (Remote.canonical_policy ht).recv
  have hB := p.hs
  refine ⟨?_,?_,?_⟩
  · intro hx
    obtain ⟨ℓ,θ,c,hl,hu,hw,hs⟩ := way_interval hrow hx
    exact (hs e he.1).trans (first_travel (post_cont _) (post_mono _) (by positivity)
      hg ho hp hr hl hu hD hw)
  · intro hx
    have hn : 0 < d := lt_of_lt_of_le (by norm_num) hx.1
    rcases le_total d 1.55 with h|h
    · obtain ⟨ℓ,θ,c,hl,hu,hw,hs⟩ := way_second hrow (d:=d) ⟨hx.1,h⟩
      exact (hs e he.1).trans (second_travel (post_cont _) (post_mono _) (by positivity)
        hg ho hp hr hn hl hu hD hw)
    obtain ⟨l,w,hi,ha⟩ := edge_a (d:=d) ⟨h,hx.2⟩
    have hj : (ρ=0.24 ∧ L=4.35) ∨ (ρ=0.27 ∧ L=3.32) := by
      rcases hrow with h|h
      · exact .inl ⟨h.1,h.2.2.1⟩
      exact .inr ⟨h.1,h.2.2.1⟩
    have ht' := path_arc ha (post_cont _) (by positivity) hg hi hj hr hp hD hn
    change L+0.65*e ≤ s
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left he.1 (by norm_num))) ht'.le
  intro hx
  rcases le_total d 5.4 with h|h
  · obtain ⟨l,w,hi,ha⟩ := edge_b (d:=d) ⟨hx,h⟩
    have hj : (ρ=0.24 ∧ J=3.34) ∨ (ρ=0.27 ∧ J=2.96) := by
      rcases hrow with h|h
      · exact .inl ⟨h.1,h.2.2.2⟩
      exact .inr ⟨h.1,h.2.2.2⟩
    have ht' := path_arc ha (post_cont _) (by positivity) hg hi hj hr hp hD (by linarith only [hx])
    change J+0.8*e ≤ s
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left he.1 (by norm_num))) ht'.le
  have hmax : ρ ≤ 0.27 ∧ J ≤ 3.34 := by
    rcases hrow with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩ <;> norm_num
  exact le_trans (add_le_add_left hmax.2 _) (far_travel hp (hr.trans hmax.1) h hD he.1)

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracRiseTravel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def allowed (K L J s v : ℝ) :=
  0 ≤ v ∧ (v ≤ max 0.06 (s/K) ∨ (J ≤ s ∧ 3.4 ≤ v) ∨ L ≤ s)

def cover (K L J z c s b : ℝ) := ∀ v, allowed K L J s v → heightScore c z v ≤ b

theorem physical (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hrow : TravelSpec V a b j) (hr : R (p.fit T) (T r) ≤ V)
    (hd : 1.5 ≤ T r-r) (he : e ≤ min (T r-r) 4.6-1.5)
    (hK : 0 < K) (ha : K ≤ a+0.28*e) (hb : L ≤ b+0.65*e) (hj : J ≤ j+0.8*e)
    (hs : 0 ≤ s) : allowed K L J s (T (r+s)-T r) := by
  let v := T (r+s)-T r
  have hv : 0 ≤ v :=
    sub_nonneg.mpr (mono_choice p.Kpos (Remote.canonical_policy ht).opt (le_add_of_nonneg_right hs))
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hg := Probe.eq_S4_5 ht hrow (ho r) (s:=s) (d:=v) (by rw [show T r+v=T (r+s) by unfold v;ring];exact ho _) hr hd
  dsimp only at hg
  refine ⟨hv,?_⟩
  rcases le_total v 0.06 with h|h
  · exact .inl (le_max_of_le_left h)
  rcases le_total v 1.47 with hh|hh
  · rcases min_le_iff.mp (hg.1 ⟨h,hh⟩) with h1 | h1
    · left
      apply le_max_of_le_right
      rw [le_div_iff₀ hK]
      exact le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith only [ha,he]) hv) h1
    exact .inr (.inr (by linarith only [h1,hb,he]))
  rcases le_total v 3.4 with h1|h1
  · exact .inr (.inr (by linarith only [hg.2.1 ⟨hh,h1⟩,hb,he]))
  exact .inr (.inl ⟨by linarith only [hg.2.2 h1,hj,he],h1⟩)

def cut (K L J c : ℝ) := min (K*c) (min L J)

theorem before_cut (hk : 0 < K) (hc : 0.06 ≤ c) (hs : s < cut K L J c)
    (hv : allowed K L J s v) : heightScore c z v ≤ 0 := by
  obtain ⟨h1,h2,h3⟩ := show s < K*c ∧ s < L ∧ s < J by simpa [cut] using hs
  have h : v ≤ c := by
    rcases hv.2 with h|h|h
    · exact le_trans h (max_le hc ((div_le_iff₀ hk).mpr (by linarith only [h1])))
    · exact (not_le.mpr h3 h.1).elim
    exact (not_le.mpr h2 h).elim
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.exp_pos _).le

theorem cover_nonneg (hk : 0 < K) (hc : 0 ≤ c) (hs : cut K L J c ≤ t)
    (hb : cover K L J z c t b) : 0 ≤ b := by
  have pos (v : ℝ) (hv : c ≤ v) (h : allowed K L J t v) :=
    le_trans (show 0 ≤ heightScore c z v from mul_nonneg (sub_nonneg.mpr hv) (Real.exp_pos _).le)
      (hb v h)
  rcases min_le_iff.mp hs with h|h
  · exact pos c le_rfl ⟨hc,.inl (le_max_of_le_right ((le_div_iff₀ hk).mpr (by linarith only [h])))⟩
  rcases min_le_iff.mp h with h|h
  · exact pos c le_rfl ⟨hc,.inr (.inr h)⟩
  exact pos (max c 3.4) (le_max_left ..)
    ⟨hc.trans (le_max_left ..),.inr (.inl ⟨h,le_max_right ..⟩)⟩

end Wits.Gaussian.Local.Low.Rise
end
end
