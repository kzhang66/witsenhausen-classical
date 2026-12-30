/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracFarGrid_M

public import WitsBenchmark.PracTwoMass_M
public import WitsBenchmark.PracDenPair_M
public import WitsBenchmark.PracHalfBox
public import WitsBenchmark.PracTrapezoid



public import WitsBenchmark.PracLogCore



public import WitsBenchmark.PracBinCost

public import WitsBenchmark.PracHorner
public import WitsBenchmark.PracSides

public import WitsBenchmark.PracShiftPrice


/- Source module: PracDProfile_M -/
@[expose] public section

/-! ### PracDProfile -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def coeff (r : ℝ) := (0.35-r)/0.972^2
def vertex (r s : ℝ) := s/(1+25*coeff r)
def clippedD (r s : ℝ) := min 0.972 (vertex r s)

theorem coeff_nn (hr : r ≤ 0.35) : 0 ≤ coeff r :=
  div_nonneg (sub_nonneg.mpr hr) (sq_nonneg _)

theorem square_profile (hr : r ≤ 0.35) (s d : ℝ) :
    quadratic r s d = quadratic r s (vertex r s) +
      (coeff r+0.04)*(d-vertex r s)^2 := by
  have hh : (1+25*coeff r)*vertex r s = s :=
    mul_div_cancel₀ _ (by linarith [coeff_nn hr] : 1+25*coeff r ≠ 0)
  have h1 := congrArg (fun x => x*d) hh
  have h2 := congrArg (fun x => x*vertex r s) hh
  have he (u : ℝ) : quadratic r s u = r+coeff r*u^2+0.04*(s-u)^2 := by
    unfold quadratic coeff;ring
  rw [he,he]
  linear_combination (2/25)*h1 - (2/25)*h2

theorem exactD (hr : r ≤ 0.35) (hs : 0 ≤ s) :
    profileD r s = quadratic r s (clippedD r s) := by
  have hn := coeff_nn hr
  have hv : 0 ≤ vertex r s := by unfold vertex;positivity
  refine le_antisymm (profile_le r s ⟨le_min (by norm_num) hv,min_le_left _ _⟩) ?_
  obtain ⟨d,hd,he⟩ := attained r s
  rw [he,square_profile hr s (clippedD r s),square_profile hr s d]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [clippedD]
  rcases le_total (vertex r s) 0.972 with h|h
  · rw [min_eq_right h,sub_self]
    simpa using sq_nonneg (d-vertex r s)
  rw [min_eq_left h,sub_sq_comm,sub_sq_comm d]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left hd.2 _) 2

def baseD (r : ℕ) := 59049+15625*(35-r)
def numeratorD (r j : ℕ) := min (243*baseD r) (10*j*59049)
def divisorD (r : ℕ) := 250*baseD r
def stepD (r j : ℕ) := 10*j*baseD r-numeratorD r j
def rawD (r j : ℕ) :=
  r*59049*divisorD r^2 + 62500*(35-r)*numeratorD r j^2 + 4*59049*stepD r j^2
def normalD (r : ℕ) := 100*59049*divisorD r^2
def profileInt (r j : ℕ) := (10^8*rawD r j)/normalD r

theorem base_pos (r : ℕ) : 0 < baseD r := by unfold baseD;omega

theorem step_nonneg (r j : ℕ) : numeratorD r j ≤ 10*j*baseD r :=
  (min_le_right _ _).trans (Nat.mul_le_mul_left _ (by unfold baseD;omega))

end Wits.Gaussian.Local.Numbers
end
end

/-! ### PracMassRow -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

theorem source_entries : (List.range 501).map massInt =
    [319152122,319141909,319111273,319060220,318988759,318896905,318784674,318652089,318499174,318325959,318132478,317918767,317684867,317430824,317156685,316862503,316548335,316214240,315860282,315486529,315093051,314679925,314247227,313795042,313323454,312832553,312322432,311793188,311244920,310677733,310091733,309487031,308863740,308221978,307561865,306883525,306187084,305472674,304740426,303990478,303222969,302438041,301635840,300816514,299980214,299127095,298257313,297371029,296468403,295549602,294614792,293664144,292697831,291716027,290718910,289706659,288679458,287637489,286580940,285509998,284424855,283325703,282212737,281086152,279946148,278792925,277626684,276447628,275255963,274051894,272835632,271607383,270367361,269115775,267852841,266578772,265293784,263998094,262691919,261375479,260048992,258712679,257366761,256011460,254646999,253273599,251891486,250500882,249102013,247695102,246280375,244858058,243428374,241991551,240547813,239097385,237640495,236177365,234708223,233233292,231752797,230266962,228776012,227280169,225779656,224274696,222765510,221252319,219735344,218214803,216690916,215163900,213633972,212101348,210566242,209028869,207489441,205948169,204405264,202860934,201315388,199768832,198221470,196673506,195125142,193576579,192028016,190479650,188931677,187384291,185837684,184292048,182747571,181204440,179662841,178122957,176584969,175049058,173515400,171984173,170455548,168929699,167406794,165887001,164370485,162857410,161347937,159842225,158340430,156842707,155349208,153860083,152375481,150895546,149420421,147950248,146485166,145025309,143570812,142121807,140678423,139240786,137809020,136383248,134963590,133550162,132143078,130742453,129348394,127961010,126580405,125206683,123839944,122480284,121127801,119782585,118444729,117114320,115791443,114476183,113168620,111868832,110576895,109292884,108016869,106748920,105489104,104237484,102994122,101759079,100532412,99314175,98104422,96903203,95710566,94526558,93351223,92184601,91026733,89877656,88737406,87606014,86483512,85369929,84265292,83169625,82082952,81005292,79936664,78877086,77826571,76785134,75752784,74729531,73715382,72710342,71714415,70727603,69749906,68781322,67821847,66871477,65930205,64998021,64074917,63160881,62255899,61359956,60473037,59595124,58726197,57866236,57015219,56173122,55339921,54515589,53700100,52893424,52095532,51306392,50525973,49754239,48991158,48236693,47490808,46753464,46024622,45304242,44592284,43888706,43193464,42506515,41827814,41157316,40494974,39840741,39194570,38556411,37926215,37303932,36689511,36082901,35484049,34892903,34309409,33733514,33165162,32604300,32050871,31504820,30966090,30434624,29910366,29393257,28883239,28380255,27884245,27395151,26912913,26437472,25968768,25506742,25051332,24602478,24160121,23724199,23294651,22871417,22454435,22043645,21638985,21240394,20847811,20461174,20080423,19705495,19336331,18972868,18615045,18262803,17916079,17574812,17238943,16908411,16583154,16263114,15948229,15638440,15333688,15033912,14739053,14449052,14163852,13883391,13607614,13336461,13069874,12807797,12550172,12296941,12048049,11803440,11563056,11326843,11094746,10866709,10642677,10422598,10206416,9994078,9785532,9580724,9379603,9182116,8988211,8797839,8610947,8427486,8247407,8070658,7897192,7726960,7559913,7396005,7235187,7077413,6922636,6770811,6621892,6475834,6332592,6192122,6054381,5919324,5786910,5657097,5529841,5405102,5282838,5163010,5045577,4930499,4817738,4707254,4599010,4492967,4389088,4287337,4187676,4090071,3994484,3900882,3809230,3719492,3631637,3545630,3461438,3379028,3298370,3219431,3142181,3066587,2992621,2920252,2849450,2780187,2712434,2646163,2581346,2517956,2455965,2395346,2336075,2278124,2221469,2166084,2111945,2059027,2007306,1956760,1907364,1859096,1811934,1765855,1720838,1676861,1633903,1591944,1550964,1510941,1471857,1433692,1396428,1360045,1324525,1289850,1256003,1222966,1190721,1159252,1128543,1098577,1069338,1040811,1012980,985830,959347,933515,908320,883749,859788,836423,813640,791428,769772,748662,728083,708025,688476,669423,650856,632763,615135,597958,581225,564923,549044,533576,518512,503840,489552,475639,462092,448902,436060,423559,411390,399545,388016,376795,365876,355250,344911,334851,325064,315543,306281,297272,288510,279987,271700,263640,255803,248184,240776,233574,226573,219768,213153,206725,200477,194406,188506,182774,177205,171795,166539,161433,156475,151658,146981,142438,138028,133745,129587,125550,121631,117827,114134,110550,107072] := by decide +kernel

end Wits.Gaussian.Local.Numbers
end
end
end

/- Source module: PracDInteger -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem base_value {r : ℕ} (hr : r ≤ 35) :
    (baseD r:ℝ) = 59049*(1+25*coeff (r/100)) := by
  rw [baseD,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr,coeff]
  push_cast
  ring

theorem clipped_value {r : ℕ} (hr : r ≤ 35) (j : ℕ) :
    clippedD (r/100) (j/25) = (numeratorD r j:ℝ)/(divisorD r:ℝ) := by
  have h1 : (0:ℝ) < baseD r := by exact_mod_cast base_pos r
  have h2 : (0:ℝ) < divisorD r := by unfold divisorD;push_cast;positivity
  have hh : (0:ℝ) < 1+25*coeff (r/100) := by linarith only [base_value hr,h1]
  have h3 : vertex (r/100) (j/25)*divisorD r = 10*(j:ℝ)*59049 := by
    rw [vertex,divisorD,Nat.cast_mul,base_value hr]
    push_cast;field_simp;ring
  have h4 : 0.972*(divisorD r:ℝ) = 243*(baseD r:ℝ) := by
    rw [divisorD];push_cast;ring
  rw [eq_div_iff h2.ne',clippedD,numeratorD]
  push_cast
  rcases le_total 0.972 (vertex (r/100) (j/25)) with h|h
  · rw [min_eq_left h,h4,min_eq_left (by linarith only [mul_le_mul_of_nonneg_right h h2.le,h3,h4] :
      (243:ℝ)*baseD r ≤ 10*j*59049)]
  rw [min_eq_right h,h3,min_eq_right (by linarith only [mul_le_mul_of_nonneg_right h h2.le,h3,h4] :
    10*(j:ℝ)*59049 ≤ 243*baseD r)]

theorem delta_value (r j : ℕ) :
    (j:ℝ)/25-(numeratorD r j:ℝ)/(divisorD r:ℝ) = (stepD r j:ℝ)/(divisorD r:ℝ) := by
  have h1 : (0:ℝ) < baseD r := by exact_mod_cast base_pos r
  rw [stepD,Nat.cast_sub (step_nonneg r j),divisorD]
  push_cast
  field_simp
  ring

theorem integerD {r : ℕ} (hr : r ≤ 35) (j : ℕ) :
    profileD (r/100) (j/25) = (rawD r j:ℝ)/(normalD r:ℝ) := by
  have h1 : (0:ℝ) < divisorD r := by
    have h2 : (0:ℝ) < baseD r := by exact_mod_cast base_pos r
    unfold divisorD;push_cast;positivity
  have h2 : (r:ℝ) ≤ 35 := by exact_mod_cast hr
  rw [exactD (by linarith) (by positivity),clipped_value hr,quadratic,delta_value,rawD,normalD]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr]
  push_cast
  field_simp
  ring

end Wits.Gaussian.Local.Numbers
end
end

/- Source module: PracPriceExact -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem division (m d : ℕ) (hd : 0 < d) :
    ((m/d:ℕ):ℝ) ≤ (m:ℝ)/d ∧ (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := by
  have h1 : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h1,div_lt_iff₀ h1]
  have hh : m < (m/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_add_one _)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self m d,by exact_mod_cast hh⟩

theorem exact_floor {r : ℕ} (hr : r ≤ 35) (j : ℕ) :
    (profileInt r j:ℝ)/10^8 ≤ profileD (r/100) (j/25) ∧
      profileD (r/100) (j/25) < ((profileInt r j:ℝ)+1)/10^8 := by
  have hh : 0 < normalD r := by
    have hv := base_pos r
    unfold normalD divisorD;positivity
  have hd := division (10^8*rawD r j) _ hh
  rw [integerD hr,div_le_iff₀ (by norm_num : (0:ℝ) < 10^8),lt_div_iff₀ (by norm_num : (0:ℝ) < 10^8)]
  have he : ((10^8*rawD r j:ℕ):ℝ)/(normalD r:ℝ) =
      (rawD r j:ℝ)/normalD r * 10^8 := by push_cast;ring
  rw [he] at hd
  exact hd

theorem exact_site {r : ℕ} (hr : r ≤ 35) (i j : ℤ) :
    (profileInt r (j-i).natAbs:ℝ)/10^8 ≤ profileD (r/100) |site j-site i| := by
  have he : |site j-site i| = (↑(j-i).natAbs:ℝ)/25 := by
    rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04),
      Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    ring
  rw [he]
  exact (exact_floor hr _).1

end Wits.Gaussian.Local.Numbers
end
end

/- Source module: PracTwoPointCap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)
theorem two_point (hw : w ∈ Icc (0:ℝ) 1) (x : ℝ) : log (moment w x) ≤ w*x+x^2/8 := by
  rcases le_total 0 x with h|h
  · exact two_point_pos hw h
  have hu : 1-w ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hw.2,sub_le_self _ hw.1⟩
  have he : moment w x = exp x*moment (1-w) (-x) := by
    rw [moment,moment,Real.exp_neg];field_simp;ring
  rw [he,Real.log_mul (Real.exp_pos _).ne' (moment_pos hu _).ne',Real.log_exp]
  linarith only [two_point_pos hu (neg_nonneg.mpr h)]

theorem arithmetic_log (hx : 0 < x) (hy : 0 < y) (hw : w ∈ Icc (0:ℝ) 1) :
    log ((1-w)*x+w*y) ≤ (1-w)*log x+w*log y+(log y-log x)^2/8 := by
  have he : (1-w)*x+w*y = x*moment w (log y-log x) := by
    rw [moment,Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
    field_simp
  rw [he,Real.log_mul hx.ne' (moment_pos hw _).ne']
  linarith only [two_point hw (log y-log x)]

theorem tilted_discount (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : w ∈ Icc (0:ℝ) 1) (hd : |log y-log x| ≤ d)
    (hu : (1-w)*log x+w*log y ≤ log z) :
    (1-d^2/8)*((1-w)*x+w*y) ≤ z := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h1
  have h2 : 0 < (1-w)*x+w*y := by
    rcases hw.1.eq_or_lt with h|h
    · rw [← h];simpa using hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) hx.le) (mul_pos h hy)
  have h3 := Real.add_one_le_exp (-(d^2/8))
  have h4 : log ((1-w)*x+w*y) + -(d^2/8) ≤ log z := by
    linarith only [arithmetic_log hx hy hw,hu,h1]
  have h5 := Real.exp_le_exp.mpr h4
  rw [Real.exp_add,Real.exp_log h2,Real.exp_log hz] at h5
  linarith only [h5,mul_le_mul_of_nonneg_left h3 h2.le]

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracDiscount -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def rebate (L : ℝ) := 1-L^2*0.04^2/8

theorem discount_one (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (ht : limit a b t ≤ d) :
    rebate d*((1-w)*core a t x y+w*core b t x y) ≤ core g t x y := by
  have hs : a ≤ b := by linarith only [hb]
  have hv : 0 < g := by linarith only [mul_nonneg hw.1 (sub_nonneg.mpr hs),he,ha]
  have hl := slope_cell hx hy ha (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs t
  rw [show b-a=0.04 by linarith only [hb]] at hl
  have hh := tilted_discount (core_pos hx hy ha t) (core_pos hx hy (ha.trans_le hs) t)
    (core_pos hx hy hv t) hw (hl.trans (mul_le_mul_of_nonneg_right ht (by norm_num)))
    (log_interpolate hx hy ha (ha.trans_le hs) hw he t)
  rw [mul_pow] at hh
  exact hh

theorem discount_all (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (ht : limit a b t ≤ d) :
    rebate d*((1-w)*core a t x y+w*core b t x y) ≤ core g t x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,core,harm]
  rcases hy.eq_or_lt with h'|h'
  · simp [← h',core,harm]
  exact discount_one h h' ha hb hw he ht

theorem rebate_decreases (hd : 0 ≤ d) (he : d ≤ e) : rebate e ≤ rebate d := by
  unfold rebate
  linarith only [pow_le_pow_left₀ hd he 2]

theorem knot_lower (ha : 0 < a) (hxy : 0 ≤ x ∧ 0 ≤ y)
    (h1 : x ≤ u) (h2 : y ≤ v) (hd : 0 ≤ d) (he : d ≤ e) (t : ℝ) :
    rebate e*core a t x y ≤ max (rebate d) 0 * core a t u v := by
  have hh := (rebate_decreases hd he).trans (le_max_left _ 0)
  exact (mul_le_mul_of_nonneg_right hh (core_nonneg ha.le hxy.1 hxy.2 t)).trans
    (mul_le_mul_of_nonneg_left (core_weaken ha.le hxy.1 hxy.2 h1 h2 t) (le_max_right _ _))

theorem frozen_bound (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (ht : limit a b t ≤ d)
    (h1 : u ≤ rebate d*core a t x y) (h2 : v ≤ rebate d*core b t x y) :
    (1-w)*u+w*v ≤ core g t x y := by
  have hh := discount_all hx hy ha hb hw he ht
  linarith only [hh,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2),
    mul_le_mul_of_nonneg_left h2 hw.1]

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracLeg -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem limit_pos (ha : 0 < a) (b t : ℝ) : 0 < limit a b t :=
  lt_of_lt_of_le (div_pos (by norm_num) ha) (le_max_left _ _)

theorem limit_cell (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ Icc l r) :
    limit a b t ≤ max (3/a) (b*(max r (1-l))^2-3/b) := by
  have hh : 0 ≤ max t (1-t) := by
    rcases le_total 0 t with h|h
    · exact h.trans (le_max_left _ _)
    exact le_max_of_le_right (by linarith)
  have he : max t (1-t) ≤ max r (1-l) := max_le_max ht.2 (sub_le_sub_left ht.1 _)
  exact max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh he 2) (ha.le.trans hab)) _)

theorem rebate_pos (hd : 0 ≤ d) (hd' : d ≤ 10) : 0 ≤ rebate d := by
  rw [rebate];linarith only [pow_le_pow_left₀ hd hd' 2]

structure Leg (a b g m n l r : ℝ) where
  x : ℝ
  y : ℝ
  D : ℝ
  posx : 0 < x
  posy : 0 < y
  left : ∀ t ∈ Icc l r, x ≤ m*ladder (g*t)
  right : ∀ t ∈ Icc l r, y ≤ n*weight false (g*(1-t))
  bound : ∀ t ∈ Icc l r, limit a b t ≤ D
  valid : 0 ≤ rebate D

def Leg.value (F : Leg a b g m n l r) (z : ℝ) := rebate F.D*ordinate z F.x F.y l r
def Leg.integrand (F : Leg a b g m n l r) (z t : ℝ) := rebate F.D*core z t F.x F.y

theorem Leg.safe (F : Leg a b g m n l r) (ha : 0 < a) (hz : 0 ≤ z)
    (ht : t ∈ Icc l r) :
    F.integrand z t ≤ rebate (limit a b t)*core z t (m*ladder (g*t)) (n*weight false (g*(1-t))) := by
  have h1 := (F.valid.trans (rebate_decreases (limit_pos ha b t).le (F.bound t ht)))
  exact mul_le_mul (rebate_decreases (limit_pos ha b t).le (F.bound t ht))
    (core_weaken hz F.posx.le F.posy.le (F.left t ht) (F.right t ht) t)
    (core_nonneg hz F.posx.le F.posy.le t) h1

theorem Leg.under (F : Leg a b g m n l r) (hl : l < r) (hz : 0 ≤ z) :
    F.value z ≤ ∫ t in l..r, F.integrand z t := by
  unfold Leg.value Leg.integrand
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (trapezoid F.posx F.posy hz hl) F.valid

theorem Leg.cont (F : Leg a b g m n l r) (z : ℝ) : Continuous (F.integrand z) :=
  continuous_const.mul (continuous_core F.posx F.posy z)

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracGGCell -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def Leg.exactBill (F : Leg a b g m n l r) (z : ℝ) := ∫ t in l..r, F.integrand z t

theorem leg_blend (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (hl : l < r) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (F G : Leg a b g m n l r)
    (hi : IntervalIntegrable (bill false g m n) volume l r) :
    (1-w)*F.exactBill a+w*G.exactBill b ≤ ∫ t in l..r, bill false g m n t := by
  have hv : 0 ≤ b := by linarith
  have h1 := ((continuous_const (y:=1-w)).fun_mul (F.cont a)).intervalIntegrable (μ:=volume) l r
  have h2 := ((continuous_const (y:=w)).fun_mul (G.cont b)).intervalIntegrable (μ:=volume) l r
  have hh (t : ℝ) (ht : t ∈ Icc l r) :
      (1-w)*F.integrand a t+w*G.integrand b t ≤ bill false g m n t := by
    exact frozen_bound (mul_nonneg hm (ladder_pos _).1.le) (mul_nonneg hn (weight_pos _ _).le)
      ha hb hw he le_rfl (F.safe ha ha.le ht) (G.safe ha hv ht)
  have h3 := intervalIntegral.integral_mono_on hl.le (h1.add h2) hi hh
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  exact h3

def point (N i : ℕ) := (i:ℝ)/N

theorem cell_bounds {N i : ℕ} (hi : i < N) :
    0 ≤ point N i ∧ point N i < point N (i+1) ∧ point N (i+1) ≤ 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold point
  refine ⟨by positivity,div_lt_div_of_pos_right ?_ hN,(div_le_one hN).mpr ?_⟩
  · exact_mod_cast Nat.lt_succ_self _
  exact_mod_cast hi

theorem mesh_sum {N : ℕ} (hN : 0 < N) (hi : IntegrableOn f (Ioo 0 1))
    (A : ℕ → ℝ) (hA : ∀ i, i < N →
      IntervalIntegrable f volume (point N i) (point N (i+1)) →
      A i ≤ ∫ t in point N i..point N (i+1), f t) :
    ∑ i ∈ Finset.range N, A i ≤ ∫ t in Ioo (0:ℝ) 1, f t := by
  have hh (i : ℕ) (h : i < N) : IntervalIntegrable f volume (point N i) (point N (i+1)) := by
    obtain ⟨hl,he,hr⟩ := cell_bounds h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le he.le).mpr
      (hi.mono_set (Ioo_subset_Ioo hl hr))
  refine le_trans (Finset.sum_le_sum fun i h => hA i (Finset.mem_range.mp h)
    (hh i (Finset.mem_range.mp h))) (le_of_eq ?_)
  rw [intervalIntegral.sum_integral_adjacent_intervals hh,
    show point N 0=0 by simp [point],show point N N=1 by unfold point;exact div_self (by positivity),
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracRestricted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem measurable_bill (whole : Bool) (g m n : ℝ) : Measurable (bill whole g m n) := by
  have h1 : Measurable (fun t : ℝ => ladder (g*t)) := ladder_meas.comp (by fun_prop : Measurable (fun t => g*t))
  have h2 : Measurable (fun t : ℝ => weight whole (g*(1-t))) := by
    cases whole
    · exact ladder_meas.comp (by fun_prop : Measurable (fun t => g*(1-t)))
    exact measurable_const
  have h3 : Measurable bell := by unfold bell gaussianPDFReal;fun_prop
  unfold bill core harm
  fun_prop

theorem restricted (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 0 < g) (hm : 0 ≤ m) (hn : 0 ≤ n) (a : ℝ) (whole : Bool) :
    IntegrableOn (bill whole g m n) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, bill whole g m n t) ≤
      m*rightPart h a+n*(if whole then R h (a+g) else leftPart h (a+g)) := by
  obtain ⟨h1,h2,h3⟩ := parts hc hb hh hg a
  have h4 : Integrable (second whole h a g) ∧
      (∫ t, second whole h a g t) = (if whole then R h (a+g) else leftPart h (a+g)) := by
    cases whole
    · exact h2
    exact h3
  have hi := (h1.1.const_mul m).add (h4.1.const_mul n)
  let F := (Ioo (0:ℝ) 1).indicator (bill whole g m n)
  have hF : ∀ t, 0 ≤ F t := indicator_nonneg fun t _ => core_nonneg hg.le
    (mul_nonneg hm (ladder_pos _).1.le) (mul_nonneg hn (weight_pos _ _).le) _
  have hL (t : ℝ) : F t ≤ m*fromLeft h a g t + n*second whole h a g t := by
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · rw [show F t = bill whole g m n t from indicator_of_mem ht _]
      exact half_box hg ht hm hn a h whole
    rw [show F t = 0 from indicator_of_notMem ht _]
    obtain ⟨hl,hr,hf⟩ := transport_dom hg.le h a t
    apply add_nonneg (mul_nonneg hm hl)
    apply mul_nonneg hn
    cases whole
    · exact hr
    exact hf
  have hf : Integrable F :=
    hi.mono' ((measurable_bill whole g m n).indicator measurableSet_Ioo).aestronglyMeasurable
      (.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hF t)];exact hL t)
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp hf,?_⟩
  rw [← integral_indicator measurableSet_Ioo,← h1.2,← h4.2,← integral_const_mul,
    ← integral_const_mul,← integral_add (h1.1.const_mul m) (h4.1.const_mul n)]
  exact integral_mono hf hi hL

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracKnotFloor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)

def dc (g k L : ℝ) := (g^2-k^2)*L/2
def endpoint (g k V : ℝ) := (g/k)^3*exp (-V)
def ratioMin (a b k L : ℝ) := min ((a/k)^3) (endpoint b k (dc b k L))

theorem endpoint_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (L : ℝ) :
    0 ≤ ratioMin a b k L := by
  unfold ratioMin endpoint;exact le_min (by positivity) (by positivity)

theorem raised_den (hx : 0 < x) (hy : 0 < y)
    (h1 : dc g k (t^2) ≤ v) (h2 : dc g k ((1-t)^2) ≤ v) :
    den g t x y ≤ exp v*den k t x y := by
  have hh (u : ℝ) (hv : dc g k (u^2) ≤ v) :
      exp (g^2*u^2/2) ≤ exp v*exp (k^2*u^2/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold dc at hv;linarith only [hv]
  rw [den,den,mul_add,← mul_div_assoc,← mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_right (hh t h1) hx.le)
    (div_le_div_of_nonneg_right (hh (1-t) h2) hy.le)

theorem endpoint_core (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (hg : 0 < g)
    (h1 : dc g k (t^2) ≤ v) (h2 : dc g k ((1-t)^2) ≤ v) :
    endpoint g k v*core k t x y ≤ core g t x y := by
  have hd := raised_den hx hy h1 h2
  have h3 := den_pos hx hy g t
  have h4 := den_pos hx hy k t
  rw [core_formula hx hy,core_formula hx hy]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left
    (mul_pos norm_pos (pow_pos hg 3)).le h3 hd)
  unfold endpoint
  rw [Real.exp_neg];field_simp

theorem core_min (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hg : g ∈ Icc a b) (t : ℝ) :
    min (core a t x y) (core b t x y) ≤ core g t x y := by
  have hp := ha.trans_le hg.1
  have hb := hp.trans_le hg.2
  rcases le_total 0 (slope g t x y) with hh|hh
  · refine (min_le_left _ _).trans ?_
    have hu := support_log hx hy hp ha t
    have hv : log (core a t x y) ≤ log (core g t x y) := by
      linarith only [hu,mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hg.1)]
    exact (Real.log_le_log_iff (core_pos hx hy ha t) (core_pos hx hy hp t)).mp hv
  refine (min_le_right _ _).trans ?_
  have hu := support_log hx hy hp hb t
  have hv : log (core b t x y) ≤ log (core g t x y) := by
    linarith only [hu,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hg.2)]
  exact (Real.log_le_log_iff (core_pos hx hy hb t) (core_pos hx hy hp t)).mp hv

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracMixedDiscount -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem floor_core (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hk : k ∈ Icc a b) (hg : g ∈ Icc a b)
    (h1 : t^2 ≤ l) (h2 : (1-t)^2 ≤ l) :
    ratioMin a b k l*core k t x y ≤ core g t x y := by
  have hp := ha.trans_le hk.1
  have hb := hp.trans_le hk.2
  have hu := (core_pos hx hy hp t).le
  have hd := sub_nonpos.mpr (pow_le_pow_left₀ ha.le hk.1 2)
  have hv (z : ℝ) : dc a k (z^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _)) (by norm_num)
  have hh (z : ℝ) (hh : z^2 ≤ l) : dc b k (z^2) ≤ dc b k l :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (sub_nonneg.mpr (pow_le_pow_left₀ hp.le hk.2 2))) (by norm_num)
  apply le_trans _ (core_min hx hy ha hg t)
  have hl := endpoint_core hx hy hp ha (hv t) (hv (1-t))
  rw [endpoint,neg_zero,Real.exp_zero,mul_one] at hl
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hu).trans hl)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans
      (endpoint_core hx hy hp hb (hh t h1) (hh (1-t) h2)))

def distanceCap (l r : ℝ) := (max r (1-l))^2

theorem cap_sq (hl : 0 ≤ l) (hr : r ≤ 1) (ht : t ∈ Icc l r) :
    t^2 ≤ distanceCap l r ∧ (1-t)^2 ≤ distanceCap l r := by
  exact ⟨pow_le_pow_left₀ (hl.trans ht.1) (ht.2.trans (le_max_left _ _)) _,
    pow_le_pow_left₀ (sub_nonneg.mpr (ht.2.trans hr))
      ((sub_le_sub_left ht.1 _).trans (le_max_right _ _)) _⟩

theorem mix_cell (hx : 0 < x) (hn : 0 < n)
    (ha : 0 < a) (hk : k ∈ Icc a b) (hg : g ∈ Icc a b)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (hw : ∀ t ∈ Icc l r, x ≤ ladder (g*t))
    (hi : IntervalIntegrable (bill true g 1 n) volume l r) :
    ratioMin a b k (distanceCap l r)*ordinate k x n l r ≤
    ∫ t in l..r, bill true g 1 n t := by
  let C := ratioMin a b k (distanceCap l r)
  have hp := ha.trans_le hk.1
  have hv : 0 ≤ C := endpoint_nonneg ha.le (hp.le.trans hk.2) hp _
  have h1 := (continuous_core hx hn k).intervalIntegrable (μ:=volume) l r
  have hh (t : ℝ) (ht : t ∈ Icc l r) : C*core k t x n ≤ bill true g 1 n t := by
    obtain ⟨ht1,ht2⟩ := cap_sq hl hr ht
    apply le_trans (floor_core hx hn ha hk hg ht1 ht2)
    simp only [bill,weight,if_true,mul_one,one_mul]
    exact core_weaken (ha.le.trans hg.1) hx.le hn.le (hw t ht) le_rfl _
  have h2 := intervalIntegral.integral_mono_on hlr.le (h1.const_mul C) hi hh
  rw [intervalIntegral.integral_const_mul] at h2
  exact (mul_le_mul_of_nonneg_left (trapezoid hx hn hp.le hlr) hv).trans h2

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracMixTable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem ladder_order (h1 : 0 ≤ x) (h2 : x ≤ y) : ladder x ≤ ladder y := by
  rw [ladder,ladder,abs_of_nonneg h1,abs_of_nonneg (h1.trans h2)]
  split_ifs <;> norm_num <;> linarith

def mixTerm (a b k n l r : ℝ) :=
  ratioMin a b k (distanceCap l r)*ordinate k (ladder (a*l)) n l r

theorem mix_lower (ha : 0 < a) (hk : k ∈ Icc a b) (hg : g ∈ Icc a b) (hn : 0 < n)
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) :
    (∑ i ∈ Finset.range 512, mixTerm a b k n (point 512 i) (point 512 (i+1))) -
      n*(bin (R h (z+g))+0.01) ≤ rightPart h z := by
  obtain ⟨hi,hf⟩ := restricted hc hD hh (ha.trans_le hg.1) zero_le_one hn.le z true
  have hA (i : ℕ) (h1 : i < 512)
      (h2 : IntervalIntegrable (bill true g 1 n) volume (point 512 i) (point 512 (i+1))) :
      mixTerm a b k n (point 512 i) (point 512 (i+1)) ≤
      ∫ t in point 512 i..point 512 (i+1), bill true g 1 n t := by
    obtain ⟨hl,hx,hr⟩ := cell_bounds h1
    refine mix_cell (ladder_pos _).1 hn ha hk hg hl hr hx ?_ h2
    intro t ht
    exact ladder_order (mul_nonneg ha.le hl) (mul_le_mul hg.1 ht.1 hl (ha.le.trans hg.1))
  have ht := mesh_sum (by decide : 0 < 512) hi
    (fun i => mixTerm a b k n (point 512 i) (point 512 (i+1))) hA
  have h3 : R h (z+g) ≤ bin (R h (z+g))+0.01 := by
    rw [bin];linarith only [Int.lt_floor_add_one (100*R h (z+g))]
  simp only [if_true,one_mul] at hf
  linarith only [ht,hf,mul_le_mul_of_nonneg_left h3 hn.le]

def trial (k g z : ℝ) (h : ℝ → ℝ) (j : ℕ) :=
  let n := ((j:ℝ)/64)^2
  (∑ i ∈ Finset.range 512,
    mixTerm (k-0.04) (k+0.04) k n (point 512 i) (point 512 (i+1))) -
      n*(bin (R h (z+g))+0.01)

theorem mixed_best (hk : 0.04 < k) (hg : |g-k| ≤ 0.04) (hc : Continuous h)
    (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) :
    max 0 ((Finset.Icc 1 128).sup' (by exact ⟨1,by simp⟩) (trial k g z h)) ≤ rightPart h z := by
  refine max_le (integral_nonneg (fun _ => mul_nonneg (ladder_pos _).1.le (sq_nonneg _)))
    (Finset.sup'_le _ _ ?_)
  intro j hj
  have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
  exact mix_lower (sub_pos.mpr hk) (show k ∈ Icc (k-0.04) (k+0.04) from
    ⟨by linarith,by linarith⟩)
    ⟨by linarith only [(abs_le.mp hg).1],by linarith only [(abs_le.mp hg).2]⟩
    (show 0 < ((j:ℝ)/64)^2 by positivity) hc hD hh z

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracIndexWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
variable {s N i j : ℕ}
def gap (s : ℕ) := (s:ℝ)/25
def hundred (s N i : ℕ) :=
  if 280*N ≤ 4*(s-1)*i then 100 else
  if 260*N ≤ 4*(s-1)*i then 95 else
  if 240*N ≤ 4*(s-1)*i then 76 else
  if 225*N ≤ 4*(s-1)*i then 52 else
  if 200*N ≤ 4*(s-1)*i then 27 else 10
def massW (s N i : ℕ) := (hundred s N i:ℝ)/100
def node (s N i : ℕ) := expUpper (s*s*i*i) (1250*N*N)

theorem gap_pos (hs : 0 < s) : 0 < gap s := by rw [gap];positivity

theorem hundred_pos (s N i : ℕ) : 0 < hundred s N i := by
  unfold hundred;split_ifs <;> decide

theorem massW_pos (s N i : ℕ) : 0 < massW s N i := by
  have hh := hundred_pos s N i
  unfold massW;positivity

theorem step_down (hs : 1 ≤ s) : gap (s-1) = gap s-0.04 := by
  rw [gap,gap,Nat.cast_sub hs,Nat.cast_one];ring

theorem step_up (s : ℕ) : gap (s+1) = gap s+0.04 := by
  rw [gap,gap,Nat.cast_add,Nat.cast_one];ring

theorem weight_exact (s i : ℕ) (hN : 0 < N) :
    massW s N i = ladder (gap (s-1)*point N i) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let z := gap (s-1)*point N i
  have hz : 0 ≤ z := by unfold z gap point;positivity
  have hcut (a : ℕ) : a*N ≤ 4*(s-1)*i ↔ ¬z < (a:ℝ)/100 := by
    rw [not_lt]
    have h1 : (a:ℝ)*N ≤ 4*↑(s-1:ℕ)*i ↔ a*N ≤ 4*(s-1)*i := by norm_cast
    rw [← h1]
    unfold z gap point
    rw [← mul_div_assoc,le_div_iff₀ hn]
    constructor <;> intro h <;> linarith
  change _ = ladder z
  rw [ladder,abs_of_nonneg hz,massW,hundred]
  simp only [hcut]
  push_cast
  split_ifs <;> norm_num <;> linarith

theorem node_lower (hs : s ≤ 200) (hN : 0 < N) (hi : i ≤ N) :
    exp ((gap s)^2*(point N i)^2/2) ≤ amount (node s N i) := by
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs hs) hi) hi
  have h1 : s*s*i*i ≤ 32*(1250*N*N) := hu.trans (by exact le_of_eq (by ring))
  have h2 := exp_upper _ _ (by positivity : 0 < 1250*N*N) h1
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [gap,point];push_cast;ring

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracGGTable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

variable {N : ℕ} {A B : ℕ → ℝ}
def Supports (N : ℕ) (a b g m n : ℝ) (A B : ℕ → ℝ) : Prop :=
  ∀ i, i < N → ∃ F G : Leg a b g m n (point N i) (point N (i+1)),
    A i ≤ F.exactBill a ∧ B i ≤ G.exactBill b

theorem gg_table (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hN : 0 < N) (ht : Supports N a b g m n A B) (z : ℝ) :
    (1-w)*(∑ i ∈ Finset.range N, A i)+w*(∑ i ∈ Finset.range N, B i) ≤
      m*rightPart h z+n*leftPart h (z+g) := by
  have hg : 0 < g := by
    linarith only [he,ha,mul_nonneg hw.1 (by linarith only [hb] : 0 ≤ b-a)]
  obtain ⟨hi,hf⟩ := restricted hc hD hh hg hm hn z false
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans (mesh_sum hN hi _ ?_) hf
  intro i h1 h2
  obtain ⟨F,G,h3,h4⟩ := ht i h1
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left h4 hw.1))
    (leg_blend ha hb hw he (cell_bounds h1).2.1 hm hn F G h2)

open Sites

def knot0 (g : ℝ) := (0.04:ℝ)*⌊g/0.04⌋
def fraction (g : ℝ) := Int.fract (g/0.04)
theorem between_knots (g : ℝ) :
    fraction g ∈ Icc (0:ℝ) 1 ∧ g = (1-fraction g)*knot0 g+fraction g*(knot0 g+0.04) := by
  refine ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
  unfold fraction knot0 Int.fract;ring

theorem gap_test (z g : ℝ) (F : ℝ → ℝ) :
    Integrable (fun t => F (move (z+g) t-move z t)) uniform ∧
    (∫ t, F (move (z+g) t-move z t) ∂uniform) =
      (1-fraction g)*F (knot0 g)+fraction g*F (knot0 g+0.04) := by
  let A := F (knot0 g)
  let B := (F (knot0 g+0.04)-A)/0.04
  have he : (fun t => F (move (z+g) t-move z t)) =
      (fun t => A+B*((move (z+g) t-move z t)-knot0 g)) := by
    ext t
    have hh := (gap_round z (z+g)).2 t
    rw [add_sub_cancel_left,mul_add,mul_one] at hh
    change move (z+g) t-move z t = knot0 g ∨ move (z+g) t-move z t = knot0 g+0.04 at hh
    rcases hh with h|h <;> rw [h] <;> unfold B A <;> ring
  have hi : Integrable (fun t => move (z+g) t-move z t) uniform :=
    (move_mean (z+g)).1.sub (move_mean z).1
  have hj : Integrable (fun t => move (z+g) t-move z t-knot0 g) uniform := hi.sub (integrable_const (knot0 g))
  rw [he]
  refine ⟨(integrable_const A).add (hj.const_mul B),?_⟩
  rw [integral_add (integrable_const A) (hj.const_mul B),integral_const_mul,
    integral_sub hi (integrable_const (knot0 g)),(gap_round z (z+g)).1,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  have hh : z+g-z-knot0 g = fraction g*0.04 := by
    linarith only [(between_knots g).2]
  rw [hh]
  unfold B A;ring

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracDenominator -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5000
variable {s N i j : ℕ}

def av (k x l r : ℝ) := (exp (k^2*l^2/2)+exp (k^2*r^2/2))/(2*x)
def valueAt (s N i : ℕ) := node s N i+node s N (i+1)
def charged (s N i : ℕ) := up (valueAt s N i*50) (hundred s N i)
def unweighted (s N i : ℕ) := up (valueAt s N i) 2

theorem av_pos (hx : 0 < x) (k l r : ℝ) : 0 < av k x l r := by unfold av;positivity

theorem two_nodes (hs : s ≤ 200) (hi : i < N) :
    exp (gap s^2*point N i^2/2)+exp (gap s^2*point N (i+1)^2/2) ≤ amount (valueAt s N i) := by
  have hn : 0 < N := by omega
  rw [amount,valueAt,Nat.cast_add,add_div]
  exact add_le_add (node_lower hs hn hi.le) (node_lower hs hn hi)

theorem charged_le (hs : s ≤ 200) (hi : i < N) :
    av (gap s) (massW s N i) (point N i) (point N (i+1)) ≤ amount (charged s N i) := by
  have hv := hundred_pos s N i
  have hh : (0:ℝ) < hundred s N i := by exact_mod_cast hv
  have hu := unit_r
  apply le_trans (div_le_div_of_nonneg_right (two_nodes hs hi)
    (mul_nonneg (by norm_num) (massW_pos s N i).le))
  rw [charged,amount,amount,massW]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (up_r (valueAt s N i*50) hv) hu.le)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem unweighted_le (hs : s ≤ 200) (hi : i < N) :
    av (gap s) 1 (point N i) (point N (i+1)) ≤ amount (unweighted s N i) := by
  rw [av,mul_one]
  apply le_trans (div_le_div_of_nonneg_right (two_nodes hs hi) (by norm_num : (0:ℝ) ≤ 2))
  rw [unweighted,amount,amount]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (up_r (valueAt s N i) (show 0 < 2 by decide)) unit_r.le)
  rw [Nat.cast_ofNat];ring

theorem reversed (hi : i < N) (k y : ℝ) :
    av k y (point N (N-1-i)) (point N (N-1-i+1)) =
      av k y (1-point N i) (1-point N (i+1)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh (j : ℕ) (hj : j ≤ N) : point N (N-j) = 1-point N j := by
    rw [point,point,Nat.cast_sub hj];field_simp
  rw [show N-1-i+1=N-i by omega,show N-1-i=N-(i+1) by omega,hh _ hi,hh _ hi.le,av,av,add_comm]

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracQuotientInput -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
def cell (A B D j f : ℕ) := unit*f*(j*j)/(A*(j*j)+D*D*B)

variable {A B D j : ℕ}

theorem cell_round (hp : 0 < amount A) (hd : 0 < D) (hj : 0 < j) (f B : ℕ) :
    amount (cell A B D j f) ≤ amount f/(amount A+amount B/((j:ℝ)/D)^2) := by
  have hu := unit_r
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hm : 0 < A := by
    by_contra! h
    have hx := Nat.eq_zero_of_le_zero h
    simp [amount,hx] at hp
  have h1 := (Numbers.division (unit*f*(j*j)) (A*(j*j)+D*D*B) (by positivity)).1
  unfold amount cell
  refine le_trans (div_le_div_of_nonneg_right h1 hu.le) (le_of_eq ?_)
  push_cast
  have ha : (0:ℝ) < A := by exact_mod_cast hm
  field_simp

theorem reduced_ordinate (hx : 0 < x) (hy : 0 < y) (hq : 0 < d) (k l r : ℝ) :
    ordinate k x (d*y) l r =
      (r-l)*unitFactor*k^3/(av k x l r+av k y (1-l) (1-r)/d) := by
  have he : den k l x (d*y)+den k r x (d*y) =
      2*(av k x l r+av k y (1-l) (1-r)/d) := by
    unfold den av
    field_simp;ring
  rw [ordinate,he,mul_assoc 2 unitFactor (k^3),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)];ring

theorem term_safe (hx : 0 < x) (hy : 0 < y) (hd : 0 < D) (hj : 0 < j)
    (hk : 0 ≤ k) (hl : l ≤ r) (f : ℕ) (hf : amount f ≤ e)
    (ha : av k x l r ≤ amount A)
    (hb : av k y (1-l) (1-r) ≤ amount B) :
    (r-l)*rho*k^3*amount (cell A B D j f) ≤
      e*ordinate k x (((j:ℝ)/D)^2*y) l r := by
  have hq : 0 < ((j:ℝ)/D)^2 := by positivity
  have hp := (av_pos hx _ _ _).trans_le ha
  have h1 := add_le_add ha (div_le_div_of_nonneg_right hb hq.le)
  have hv := add_pos (av_pos hx k l r) (div_pos (av_pos hy k (1-l) (1-r)) hq)
  have h2 := (cell_round hp hd hj f B).trans (div_le_div_of_nonneg_left (amount_nonneg f) hv h1)
  have h3 := h2.trans (div_le_div_of_nonneg_right hf hv.le)
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left normal_lower.2 (sub_nonneg.mpr hl)) (pow_nonneg hk 3)
  have h5 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) norm_pos.le) (pow_nonneg hk 3)
  rw [reduced_ordinate hx hy hq]
  exact (mul_le_mul h4 h3 (amount_nonneg _) h5).trans (le_of_eq (by ring))

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracCellFormula -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5000
variable {s N i j d : ℕ}

def denB (whole : Bool) (s N i : ℕ) :=
  if whole then unweighted s N (N-1-i) else charged s N (N-1-i)
def weightB (whole : Bool) (s N i : ℕ) :=
  if whole then (1:ℝ) else massW s N (N-1-i)

theorem weightB_pos (whole : Bool) (s N i : ℕ) : 0 < weightB whole s N i := by
  cases whole
  · exact massW_pos _ _ _
  exact one_pos

theorem denB_le (hs : s ≤ 200) (hi : i < N) (whole : Bool) :
    av (gap s) (weightB whole s N i) (1-point N i) (1-point N (i+1)) ≤ amount (denB whole s N i) := by
  rw [← reversed hi]
  cases whole <;> simp only [weightB,denB,Bool.false_eq_true,if_false,if_true]
  · exact charged_le hs (by omega : N-1-i < N)
  exact unweighted_le hs (by omega : N-1-i < N)

def cellPay (whole : Bool) (s d j N i f : ℕ) :=
  cell (charged s N i) (denB whole s N i) d j f

theorem cell_bound (hs : s ≤ 200) (hi : i < N) (hd : 0 < d) (hj : 0 < j)
    (whole : Bool) (f : ℕ) (hf : amount f ≤ e) :
    rho*gap s^3*amount (cellPay whole s d j N i f)/N ≤
      e*ordinate (gap s) (massW s N i) (((j:ℝ)/d)^2*weightB whole s N i)
        (point N i) (point N (i+1)) := by
  have ht := term_safe (massW_pos _ _ _) (weightB_pos _ _ _ _) hd hj
    (by unfold gap;positivity : 0 ≤ gap s) (cell_bounds hi).2.1.le f hf
    (charged_le hs hi) (denB_le hs hi whole)
  exact le_trans (le_of_eq (by unfold cellPay point;push_cast;ring)) ht

def top (N i : ℕ) := max (i+1) (N-i)
def exponentN (s N i : ℕ) := (2*s+1)*top N i*top N i
def exponentD (N : ℕ) := 1250*N*N
def factorM (s N i : ℕ) :=
  min (unit*(s-1)^3/s^3)
    (unit*unit*(s+1)^3/(expUpper (exponentN s N i) (exponentD N)*s^3))

theorem top_limit (hi : i < N) : top N i ≤ N := max_le hi (Nat.sub_le _ _)

theorem top_real (hi : i < N) : distanceCap (point N i) (point N (i+1)) =
    ((top N i:ℝ)/N)^2 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [distanceCap,point,point,show 1-(i:ℝ)/N = (↑(N-i):ℝ)/N by
    rw [Nat.cast_sub hi.le];field_simp]
  unfold top
  rcases le_total (i+1) (N-i) with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
      (show (↑(i+1):ℝ) ≤ ↑(N-i) by exact_mod_cast h) hp.le)]
  rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
    (show (↑(N-i):ℝ) ≤ ↑(i+1) by exact_mod_cast h) hp.le)]

theorem touched (hi : i < N) (s : ℕ) :
    dc (gap (s+1)) (gap s) (distanceCap (point N i) (point N (i+1))) =
    (exponentN s N i:ℝ)/(exponentD N:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [dc,top_real hi,exponentN,exponentD,gap,gap]
  push_cast;field_simp;ring

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracTableRebate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
variable {s N i j : ℕ}

def cutoff (s N i : ℕ) := max (3/gap (s-1))
  (gap (s+1)*distanceCap (point N i) (point N (i+1))-3/gap (s+1))

def factorG (s N i : ℕ) := ⌊(unit:ℝ)*rebate (cutoff s N i)⌋₊

theorem cutoff_cap (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    0 ≤ cutoff s N i ∧ cutoff s N i ≤ 10 := by
  have hp : 3 ≤ gap (s-1) := by
    have hh : (87:ℝ) ≤ ↑(s-1:ℕ) := by exact_mod_cast (show 87 ≤ s-1 by omega)
    unfold gap;linarith only [hh]
  have hv : 0 < gap (s+1) := gap_pos (by omega)
  have ha : gap (s+1) ≤ 10 := by
    have hh : (↑(s+1):ℝ) ≤ 201 := by exact_mod_cast (show s+1 ≤ 201 by omega)
    unfold gap;linarith only [hh]
  have hu : distanceCap (point N i) (point N (i+1)) ≤ 1 := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [top_real hi]
    exact pow_le_one₀ (by positivity) ((div_le_one hn).mpr (by exact_mod_cast top_limit hi))
  have ht := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hp
  refine ⟨le_max_of_le_left (by positivity),max_le ?_ ?_⟩
  · rw [div_le_iff₀ ht];linarith
  linarith only [div_pos (by norm_num : (0:ℝ)<3) hv,mul_le_mul_of_nonneg_left hu hv.le,ha]

theorem cutoff_floor (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    amount (factorG s N i) ≤ rebate (cutoff s N i) := by
  obtain ⟨h1,h2⟩ := cutoff_cap hs hS hi
  rw [amount,factorG,div_le_iff₀ unit_r,mul_comm _ (unit:ℝ)]
  exact Nat.floor_le (mul_nonneg unit_r.le (rebate_pos h1 h2))

theorem limit_dominates (hs : 88 ≤ s) (ha : gap (s-1) ≤ a)
    (hb : b ≤ gap (s+1)) (hab : a ≤ b) (ht : t ∈ Icc (point N i) (point N (i+1))) :
    limit a b t ≤ cutoff s N i := by
  have hu := gap_pos (show 0 < s-1 by omega)
  have hv := hu.trans_le ha
  refine (limit_cell hv hab ht).trans (max_le_max ?_ ?_)
  · exact div_le_div_of_nonneg_left (by norm_num) hu ha
  exact sub_le_sub (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (div_le_div_of_nonneg_left (by norm_num) (hv.trans_le hab) hb)

theorem left_weight (hs : 88 ≤ s) (hg : gap (s-1) ≤ g) (hi : i < N)
    (ht : t ∈ Icc (point N i) (point N (i+1))) :
    massW s N i ≤ ladder (g*t) := by
  rw [weight_exact _ _ (by omega : 0 < N)]
  have hp := gap_pos (show 0 < s-1 by omega)
  have hl := (cell_bounds hi).1
  exact ladder_order (mul_nonneg hp.le hl) (mul_le_mul hg ht.1 hl (hp.le.trans hg))

theorem right_weight (hs : 88 ≤ s) (hg : gap (s-1) ≤ g) (hi : i < N)
    (ht : t ∈ Icc (point N i) (point N (i+1))) :
    massW s N (N-1-i) ≤ ladder (g*(1-t)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh (j : ℕ) (hj : j ≤ N) : point N (N-j) = 1-point N j := by
    rw [point,point,Nat.cast_sub hj];field_simp
  apply left_weight hs hg (by omega)
  rw [show N-1-i+1=N-i by omega,show N-1-i=N-(i+1) by omega,hh _ hi,hh _ hi.le]
  exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracGGAverage -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {A B : ℕ → ℝ} {N : ℕ}
theorem gap_average (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (hg : 4.6 ≤ g) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ht : Supports 4200 (knot0 g) (knot0 g+0.04) g m n A B)
    (F : ℝ → ℝ) (h1 : F (knot0 g) ≤ ∑ i ∈ Finset.range 4200, A i)
    (h2 : F (knot0 g+0.04) ≤ ∑ i ∈ Finset.range 4200, B i)
    (z : ℝ) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤
      m*rightPart h z+n*leftPart h (z+g) := by
  obtain ⟨hw,he⟩ := between_knots g
  have ha : 0 < knot0 g := by linarith only [hg,he,hw.2]
  rw [(gap_test _ _ _).2]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left h2 hw.1))
    (gg_table hc hD hh ha rfl hw he hm hn (by decide) ht z)

theorem ratio_price (hg : 0 ≤ g) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ∈ Icc (0:ℝ) 1)
    (hm : 0 ≤ m) (hn : n=m*((1-w)*u+w*v)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hD : 0 ≤ D) (t : ℝ) :
    m*((1-w)*(D*core g t x (u*y))+w*(D*core g t x (v*y))) ≤
      D*core g t (m*x) (n*y) := by
  have hh := core_masses hg hx (mul_nonneg hu hy) hx (mul_nonneg hv hy)
    (sub_nonneg.mpr hw.2) hw.1 t
  rw [show (1-w)*x+w*x=x by ring,show (1-w)*(u*y)+w*(v*y)=((1-w)*u+w*v)*y by ring] at hh
  rw [hn,mul_assoc m _ y,core_scale]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hm hD)]

theorem interpolated_leg (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) (hw : w ∈ Icc (0:ℝ) 1)
    (hm : 0 < m) (hn : n=m*((1-w)*u+w*v)) (hx : 0 < x) (hy : 0 < y)
    (hD : 0 ≤ D) (hl : l < r) :
    m*((1-w)*(D*ordinate g x (u*y) l r)+w*(D*ordinate g x (v*y) l r)) ≤
      D*∫ t in l..r, core g t (m*x) (n*y) := by
  have hp : 0 < n := by
    rw [hn];apply mul_pos hm
    rcases hw.1.eq_or_lt with h|h
    · rw [← h];simpa using hu
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) hu.le) (mul_pos h hv)
  have h1 := (continuous_core hx (mul_pos hu hy) g).intervalIntegrable (μ:=volume) l r
  have h2 := (continuous_core hx (mul_pos hv hy) g).intervalIntegrable (μ:=volume) l r
  have h3 := (continuous_core (mul_pos hm hx) (mul_pos hp hy) g).intervalIntegrable (μ:=volume) l r
  have hh := intervalIntegral.integral_mono_on hl.le
    ((((h1.const_mul D).const_mul (1-w)).add ((h2.const_mul D).const_mul w)).const_mul m)
    (h3.const_mul D) (fun t _ => ratio_price hg.le hu.le hv.le hw hm.le hn hx.le hy.le hD t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((h1.const_mul D).const_mul (1-w)) ((h2.const_mul D).const_mul w)] at hh
  simp only [intervalIntegral.integral_const_mul] at hh
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trapezoid hx (mul_pos hu hy) hg.le hl) hD)
      (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trapezoid hx (mul_pos hv hy) hg.le hl) hD)
      hw.1)) hm.le

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracRatioGrid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def tab (z x y l r : ℝ) := if y=0 then 0 else ordinate z x y l r

theorem tab_cont (hx : 0 < x) (hy : 0 ≤ y) (z : ℝ) :
    Continuous (fun t => core z t x y) := by
  rcases hy.eq_or_lt with h|h
  · simp only [← h,core,harm,zero_mul,mul_zero,zero_div];exact continuous_const
  exact continuous_core hx h _

theorem tab_lower (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hl : l < r) :
    tab z x y l r ≤ ∫ t in l..r, core z t x y := by
  rcases hy.eq_or_lt with h|h
  · simp [← h,tab,core,harm]
  rw [tab,if_neg h.ne']
  exact trapezoid hx h hz hl

theorem Leg.interpolate (F : Leg a b g m n l r) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ∈ Icc (0:ℝ) 1)
    (he : F.x=k*x) (he' : F.y=k*((1-w)*u+w*v)*y) (hk : 0 ≤ k)
    (hx : 0 < x) (hy : 0 ≤ y) (hl : l < r) :
    k*((1-w)*(rebate F.D*tab z x (u*y) l r)+w*(rebate F.D*tab z x (v*y) l r)) ≤
      F.exactBill z := by
  let E := rebate F.D
  have h1 := (tab_cont hx (mul_nonneg hu hy) z).intervalIntegrable (μ:=volume) l r
  have h2 := (tab_cont hx (mul_nonneg hv hy) z).intervalIntegrable (μ:=volume) l r
  have h3 := (F.cont z).intervalIntegrable (μ:=volume) l r
  have hh (t : ℝ) : k*((1-w)*(E*core z t x (u*y))+w*(E*core z t x (v*y))) ≤ F.integrand z t := by
    rw [Leg.integrand,he,he']
    exact ratio_price hz hu hv hw hk rfl hx.le hy F.valid t
  have hint := intervalIntegral.integral_mono_on hl.le
    ((((h1.const_mul E).const_mul (1-w)).add ((h2.const_mul E).const_mul w)).const_mul k)
    h3 (fun t _ => hh t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((h1.const_mul E).const_mul (1-w)) ((h2.const_mul E).const_mul w)] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  refine le_trans ?_ hint
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tab_lower hx (mul_nonneg hu hy) hz hl) F.valid) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tab_lower hx (mul_nonneg hv hy) hz hl) F.valid) hw.1)) hk

end Wits.Gaussian.Local.Charge
end
end

/- Source module: PracFactorMix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5500
variable {s N i j : ℕ}

theorem amount_mono {v w : ℕ} (h : v ≤ w) : amount v ≤ amount w :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) unit_r.le

theorem exponent_bound (hs : s ≤ 200) (hi : i < N) :
    exp (dc (gap (s+1)) (gap s) (distanceCap (point N i) (point N (i+1)))) ≤
      amount (expUpper (exponentN s N i) (exponentD N)) := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2*s+1 ≤ 32*1250)
    (top_limit hi)) (top_limit hi)
  have hn : 0 < N := by omega
  rw [touched hi]
  apply exp_upper
  · unfold exponentD;positivity
  unfold exponentD exponentN
  exact hh.trans (le_of_eq (by ring))

theorem first_factor (hs : 0 < s) :
    amount (unit*(s-1)^3/s^3) ≤ (gap (s-1)/gap s)^3 := by
  have hu := unit_r
  refine le_trans (div_le_div_of_nonneg_right (Numbers.division _ _
    (pow_pos hs 3)).1 hu.le) (le_of_eq ?_)
  rw [gap,gap]
  push_cast;field_simp

theorem second_factor (hs : 0 < s) {u : ℕ} (he : exp v ≤ amount u) :
    amount (unit*unit*(s+1)^3/(u*s^3)) ≤ endpoint (gap (s+1)) (gap s) v := by
  have hu := unit_r
  have hp := (Real.exp_pos v).trans_le he
  have hh : 0 < u := by
    by_contra! h
    simp [amount,Nat.eq_zero_of_le_zero h] at hp
  have ht := (Numbers.division (unit*unit*(s+1)^3) (u*s^3) (by positivity)).1
  rw [endpoint,Real.exp_neg,← div_eq_mul_inv]
  apply le_trans _ (div_le_div_of_nonneg_left (by unfold gap;positivity) (Real.exp_pos _) he)
  refine le_trans (div_le_div_of_nonneg_right ht hu.le) (le_of_eq ?_)
  unfold gap amount
  push_cast;field_simp

theorem mixed_factor (hs : 0 < s) (hS : s ≤ 200) (hi : i < N) :
    amount (factorM s N i) ≤ ratioMin (gap (s-1)) (gap (s+1)) (gap s)
      (distanceCap (point N i) (point N (i+1))) := by
  rw [factorM,ratioMin]
  refine le_min ((amount_mono (min_le_left _ _)).trans (first_factor hs)) ?_
  exact (amount_mono (min_le_right _ _)).trans (second_factor hs (exponent_bound hS hi))

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracMixCost -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5500
variable {s N i j d : ℕ}
def value (whole : Bool) (s d j N : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ Finset.range N, cellPay whole s d j N i (f i)

def rational (s N v : ℕ) := rho*gap s^3*amount v/N

theorem total_exact (whole : Bool) (s d j N : ℕ) (f : ℕ → ℕ) :
    rational s N (value whole s d j N f) =
      ∑ i ∈ Finset.range N, rho*gap s^3*amount (cellPay whole s d j N i (f i))/N := by
  simp only [rational,value,amount,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]

theorem mix_amount (hs : 1 < s) (hS : s ≤ 200) (hi : i < N) (hd : 0 < d)
    (hj : 0 < j) :
    rho*gap s^3*amount (cellPay true s d j N i (factorM s N i))/N ≤
      mixTerm (gap (s-1)) (gap (s+1)) (gap s) (((j:ℝ)/d)^2) (point N i) (point N (i+1)) := by
  have ht := cell_bound hS hi hd hj true _ (mixed_factor (by omega) hS hi)
  rw [weightB,if_pos rfl,mul_one,weight_exact _ _ (by omega : 0 < N)] at ht
  exact ht

def mixedValue (s j : ℕ) := value true s 64 j 512 (factorM s 512)

theorem mixed_trial (hs : 1 < s) (hS : s ≤ 200) (hj : 0 < j) (z g : ℝ) (h : ℝ → ℝ) :
    rational s 512 (mixedValue s j) - ((j:ℝ)/64)^2*(bin (R h (z+g))+0.01) ≤
      Charge.trial (gap s) g z h j := by
  unfold mixedValue Charge.trial
  rw [total_exact,← step_down hs.le,← step_up]
  simp only [Nat.cast_ofNat]
  apply sub_le_sub_right
  exact Finset.sum_le_sum (fun i hi => mix_amount hs hS (Finset.mem_range.mp hi)
    (show 0 < 64 by decide) hj)

theorem risk_cell (hs : 1 < s) (hS : s ≤ 200) (hj : j ∈ Finset.Icc 1 128)
    (hg : |g-gap s| ≤ 0.04) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) :
    rational s 512 (mixedValue s j)-((j:ℝ)/64)^2*(bin (R h (z+g))+0.01) ≤
      rightPart h z := by
  have ha : 0.04 < gap s := by
    have he := gap_pos (show 0 < s-1 by omega)
    rw [step_down hs.le] at he
    linarith only [he]
  have hv := mixed_best ha hg hc hD hh z
  exact (mixed_trial hs hS (Finset.mem_Icc.mp hj).1 z g h).trans
    ((Finset.le_sup' (Charge.trial (gap s) g z h) hj).trans ((le_max_right _ _).trans hv))

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracMixedFinal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 7000
variable {s N i j d r : ℕ}

def pref (s : ℕ) := 10^8*phiInt*s^3
def denominator (N : ℕ) := 10^14*25^3*unit*N
def mixNum (s j r : ℕ) :=
  ((pref s*mixedValue s j)*(100*64*64):ℕ) -
  denominator 512*10^8*(r+1)*j*j

def mixedRow (s r j : ℕ) := mixNum s j r / (100*64*64*denominator 512)
def mixedEntry (s r : ℕ) :=
  (Finset.Icc 1 128).sup' (by exact ⟨1,by simp⟩) (mixedRow s r)

theorem den_positive (hN : 0 < N) : 0 < denominator N := by
  have hh := unit_pos
  unfold denominator;positivity

theorem rational_identity (s N v : ℕ) :
    ((pref s*v:ℕ):ℝ)/(denominator N:ℝ) /10^8 = rational s N v := by
  unfold pref denominator rational gap rho amount
  push_cast;ring

theorem mix_arith (s j r : ℕ) :
    (mixedRow s r j:ℝ)/10^8 ≤ max 0
      (rational s 512 (mixedValue s j)-((j:ℝ)/64)^2*((r+1:ℝ)/100)) := by
  have hd : 0 < 100*64*64*denominator 512 :=
    Nat.mul_pos (by decide) (den_positive (by decide))
  by_cases h : denominator 512*10^8*(r+1)*j*j ≤ pref s*mixedValue s j*(100*64*64)
  · have hh := (Numbers.division (mixNum s j r) _ hd).1
    apply le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 10^8))
    apply le_max_of_le_right
    rw [← rational_identity,mixNum,Nat.cast_sub h]
    have hu : (0:ℝ) < denominator 512 := by exact_mod_cast den_positive (show 0 < 512 by decide)
    push_cast
    exact le_of_eq (by field_simp;ring)
  rw [mixedRow,mixNum,Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.zero_div,Nat.cast_zero,zero_div]
  exact le_max_left _ _

theorem right_safe (hs : 1 < s) (hS : s ≤ 200)
    (hg : |g-gap s| ≤ 0.04) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hr : ⌊100*R h (z+g)⌋ = (r:ℤ)) :
    (mixedEntry s r:ℝ)/10^8 ≤ rightPart h z := by
  have hn : 0 ≤ rightPart h z :=
    integral_nonneg (fun _ => mul_nonneg (ladder_pos _).1.le (sq_nonneg _))
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.Icc 1 128 : Finset ℕ).Nonempty from ⟨1,by simp⟩) (mixedRow s r)
  have hb := risk_cell hs hS hj hg hc hD hh z
  rw [bin,hr,Int.cast_natCast,show (r:ℝ)/100+0.01 = (r+1:ℝ)/100 by ring] at hb
  rw [mixedEntry,he]
  exact (mix_arith s j r).trans (max_le hn hb)

theorem left_safe (hs : 1 < s) (hS : s ≤ 200)
    (hg : |g-gap s| ≤ 0.04) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hr : ⌊100*R h (z-g)⌋ = (r:ℤ)) :
    (mixedEntry s r:ℝ)/10^8 ≤ leftPart h z := by
  have hu : |(-1:ℝ)|=1 := by norm_num
  obtain ⟨ha,hb,hv⟩ := turn_growth hc hD hh hu z
  rw [← opposite hc z]
  apply right_safe hs hS hg ha hb hv
  rw [zero_add,turn_risk hc hu,neg_one_mul,← sub_eq_add_neg]
  exact hr

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracRationalFactor_M -/
@[expose] public section

/-! ### PracRationalFactor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 7500
variable {s N i : ℕ}

def numLeft (s N : ℕ) := 1875*(s+1)*N^2
def numRight (s N i : ℕ) := (s+1)^2*top N i^2*(s-1)
def minusTerm (s N : ℕ) := 1875*N^2*(s-1)
def divisor (s N : ℕ) := 25*(s-1)*(s+1)*N^2
def numerator (s N i : ℕ) := max (numLeft s N) (numRight s N i - minusTerm s N)
def fullDen (s N : ℕ) := 5000*(divisor s N)^2
def intFactor (s N i : ℕ) :=
  unit*(fullDen s N-(numerator s N i)^2)/fullDen s N

theorem denom_nonzero (hs : 1 < s) (hN : 0 < N) : 0 < divisor s N := by
  have hv : 0 < s-1 := by omega
  unfold divisor;positivity

theorem numerator_cast (s N i : ℕ) :
    (numerator s N i:ℝ) = max (numLeft s N:ℝ) ((numRight s N i:ℝ) - minusTerm s N) := by
  unfold numerator
  rcases le_total (minusTerm s N) (numRight s N i) with h|h
  · rw [Nat.cast_max,Nat.cast_sub h]
  have hu := sub_nonpos.mpr (show (numRight s N i:ℝ) ≤ minusTerm s N by exact_mod_cast h)
  rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),
    max_eq_left (hu.trans (Nat.cast_nonneg _))]

theorem cutoff_cast (hs : 1 < s) (hi : i < N) :
    cutoff s N i = (numerator s N i:ℝ)/(divisor s N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (0:ℝ) < ↑(s-1:ℕ) := by exact_mod_cast (show 0 < s-1 by omega)
  have hd : (0:ℝ) < divisor s N := by exact_mod_cast denom_nonzero hs (by omega : 0 < N)
  rw [cutoff,top_real hi,numerator_cast,← max_div_div_right hd.le]
  congr 1
  · unfold gap numLeft divisor
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hp ⊢
    field_simp;ring
  unfold gap numRight minusTerm divisor
  push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hp ⊢
  field_simp;ring

end Wits.Gaussian.Local.Table
end
end

/-! ### PracTableGG -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
variable {s N i j : ℕ}

def ratio (j : ℕ) := ((j:ℝ)/256)^2
def sample (s N i j : ℕ) :=
  rho*gap s^3*amount (cellPay false s 256 j N i (factorG s N i))/N
def gridInt (s j : ℕ) :=
  pref s*value false s 256 j 4200 (factorG s 4200) / denominator 4200

theorem grid_floor (s j : ℕ) :
    (gridInt s j:ℝ)/10^8 ≤ ∑ i ∈ Finset.range 4200, sample s 4200 i j := by
  rw [gridInt]
  have hh := (Numbers.division (pref s*value false s 256 j 4200 (factorG s 4200)) _
    (den_positive (show 0 < 4200 by decide))).1
  apply le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 10^8))
  rw [rational_identity,total_exact]
  exact le_rfl

theorem sample_lower (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) (j : ℕ) :
    sample s N i j ≤ rebate (cutoff s N i) *
      tab (gap s) (massW s N i) (ratio j*massW s N (N-1-i)) (point N i) (point N (i+1)) := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j
    simp only [sample,cellPay,cell,mul_zero,Nat.zero_div,amount,Nat.cast_zero,
      zero_div,ratio,zero_pow (by decide : 2≠0),zero_mul,tab,if_pos]
    norm_num
  have hh := cell_bound hS hi (show 0 < 256 by decide) h false _ (cutoff_floor hs hS hi)
  have hh' := massW_pos s N (N-1-i)
  have hp : 0 < ratio j*massW s N (N-1-i) := by unfold ratio;positivity
  rw [tab,if_neg hp.ne']
  simpa only [Nat.cast_ofNat,weightB,Bool.false_eq_true,if_false,sample,ratio] using hh

def line (s j : ℕ) (w k : ℝ) (i : ℕ) :=
  k*((1-w)*sample s 4200 i j+w*sample s 4200 i (j+1))

theorem line_sum (hw : w ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (s j : ℕ) :
    k*((1-w)*((gridInt s j:ℝ)/10^8)+w*((gridInt s (j+1):ℝ)/10^8)) ≤
       ∑ i ∈ Finset.range 4200, line s j w k i := by
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (grid_floor s j) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (grid_floor s (j+1)) hw.1)) hk) (le_of_eq ?_)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  rfl

end Wits.Gaussian.Local.Table
end
end
end
