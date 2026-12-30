/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRisePade
public import WitsBenchmark.PracInRaw


/- Source module: PracInPdf -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {N M : ℤ}
def coord (i : ℤ) := (i:ℝ)/40
def size (i : ℤ) := (i:ℝ)/1000
def pdf (i : ℤ) := (i:ℝ)/10000000000

theorem quotient_below (h : 0 < (M:ℝ)) : ((N/M:ℤ):ℝ) ≤ (N:ℝ)/M := by
  rw [le_div_iff₀ h]
  have hh : 0 < M := by exact_mod_cast h
  exact_mod_cast Int.ediv_mul_le N hh.ne'

theorem quotient_above (h : 0 < (M:ℝ)) : (N:ℝ)/M ≤ ((1+N/M:ℤ):ℝ) := by
  apply le_of_lt
  rw [div_lt_iff₀ h]
  have hh : 0 < M := by exact_mod_cast h
  exact_mod_cast show N < (1+N/M)*M from (by rw [add_comm (1:ℤ)];exact Int.lt_ediv_add_one_mul_self N hh)

theorem pdf_coord (i : ℤ) : Rise.point (pdfArg i) = (coord i)^2/8 := by
  unfold Rise.point pdfArg coord;push_cast;ring

theorem factor_both : unitFactor ∈ Icc (0.39894:ℝ) 0.39895 := by
  have h := TableBound.normal_box
  norm_num [TableBound.prec,TableBound.cHigh,TableBound.cLow] at h
  constructor <;> linarith only [h.1,h.2]

theorem pdf_exponent (hi : |coord N| ≤ 8) :
    0 < (Rise.P (-(pdfArg N)):ℝ) ∧
    (Rise.P (-(pdfArg N)):ℝ)^16 ≤
      exp (-((coord N)^2/2))*(Rise.Q (-(pdfArg N)):ℝ)^16 ∧
    (Rise.P (pdfArg N):ℝ)^16 ≤ exp ((coord N)^2/2)*(Rise.Q (pdfArg N):ℝ)^16 := by
  have hn : Rise.point (-(pdfArg N)) = -((coord N)^2/8) := by
    rw [← pdf_coord];simp [Rise.point,neg_div]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hu
  have hv := Rise.num_pos (q:=-pdfArg N) (by rw [hn];linarith only [hu])
  refine ⟨hv,?_,?_⟩
  · have h1 := Rise.exp_lower (-pdfArg N)
    rw [Int.cast_max,Int.cast_zero,max_eq_right hv.le,hn] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [mul_pow,← pow_mul,← pow_mul,← Real.exp_nat_mul,
      show ((4:ℕ):ℝ) * -((coord N)^2/8) = -((coord N)^2/2) by push_cast;ring] at h2
    exact h2
  have h1 := Rise.exp_higher (q:=-pdfArg N) (by rw [hn];linarith only [hu,sq_nonneg (coord N)])
  rw [neg_neg,hn] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [mul_pow,← pow_mul,← pow_mul,← Real.exp_nat_mul,
    show ((4:ℕ):ℝ) * -((coord N)^2/8) = -((coord N)^2/2) by push_cast;ring,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at h2
  exact h2

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInDensity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {N M : ℤ}
theorem pdf_box (hi : |coord N| ≤ 8) :
    bell (coord N) ∈ Icc (pdf (downPdf N)) (pdf (upPdf N)) := by
  obtain ⟨hp,hl,hu⟩ := pdf_exponent hi
  have hd := Rise.num_pos (q:=pdfArg N) (by rw [pdf_coord];linarith only [sq_nonneg (coord N)])
  have hq := Rise.ratio_pos (-(pdfArg N))
  rw [bell_eq,Quad.shape]
  constructor
  · rw [pdf,downPdf,div_le_iff₀ (by norm_num)]
    apply le_trans (quotient_below (by rw [Int.cast_pow];positivity))
    rw [div_le_iff₀ (by rw [Int.cast_pow];positivity),Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat]
    have hs := mul_le_mul_of_nonneg_right factor_both.1
      (mul_nonneg (Real.exp_pos (-((coord N)^2/2))).le (pow_nonneg hq.le 16))
    linarith only [hs,hl]
  rw [pdf,upPdf,le_div_iff₀ (by norm_num)]
  apply le_trans _ (quotient_above (by rw [Int.cast_pow];positivity))
  rw [le_div_iff₀ (by rw [Int.cast_pow];positivity),Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,
    Real.exp_neg]
  have he : (exp (coord N^2/2))⁻¹ * (Rise.P (pdfArg N):ℝ)^16 ≤ (Rise.Q (pdfArg N):ℝ)^16 :=
    (inv_mul_le_iff₀ (Real.exp_pos _)).mpr hu
  have hs := mul_le_mul_of_nonneg_right factor_both.2
    (mul_nonneg (inv_pos.mpr (Real.exp_pos (coord N^2/2))).le (pow_nonneg hd.le 16))
  linarith only [hs,he]

theorem density_ratio (hx : |x| ≤ 8) (hy : |y-x| ≤ 0.05) : bell y ≤ 2*bell x := by
  have h1 : x^2-y^2 ≤ 0.8 := by
    have h2 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h2
    linarith only [neg_le_abs (x*(y-x)),h2,sq_nonneg (y-x)]
  have h3 : exp (x^2/2-y^2/2) ≤ 2 := by
    have he := Real.add_one_le_exp (-(x^2/2-y^2/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
    linarith only [he,mul_le_mul_of_nonneg_right h1 (Real.exp_pos (x^2/2-y^2/2)).le,Real.exp_pos (x^2/2-y^2/2)]
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  apply le_trans _ (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  rw [← Real.exp_add,show x^2/2-y^2/2 + -(x^2/2) = -(y^2/2) by ring]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInMin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {N M J₀ : ℤ}
theorem concave_part (ha : a ≤ 0) (hv : v ∈ Icc (0:ℝ) l) :
    min 0 (a*l^2+b*l) ≤ a*v^2+b*v := by
  rcases le_total 0 (a*v+b) with h|h
  · apply le_trans (min_le_left ..)
    linarith only [mul_nonneg hv.1 h]
  apply le_trans (min_le_right ..)
  have h1 := mul_le_mul_of_nonpos_right hv.2 ha
  have h2 := mul_le_mul_of_nonpos_right hv.2 h
  have h3 := mul_le_mul_of_nonneg_right h1 (hv.1.trans hv.2)
  linarith only [h2,h3]

theorem end_part (ha : 0 < a) (hb : -(b*10000) ≥ 2*a*l)
    (hv : v ∈ Icc (0:ℝ) l) : a*l^2+b*10000*l ≤ a*v^2+b*10000*v := by
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hv.2),
    mul_nonneg ha.le (sq_nonneg (l-v))]

theorem minimum (hv : v ∈ Icc (0:ℝ) (J₀:ℝ)) :
    (quad N M J₀:ℝ) ≤ N*v^2+(M:ℝ)*10000*v := by
  rw [quad]
  split
  next h =>
    have ha : (0:ℝ) < N := by exact_mod_cast h.1
    apply le_trans (quotient_below (by rw [Int.cast_mul,Int.cast_ofNat];positivity))
    rw [div_le_iff₀ (by rw [Int.cast_mul,Int.cast_ofNat];positivity)]
    push_cast
    linarith only [sq_nonneg (2*(N:ℝ)*v+M*10000)]
  next h =>
    rw [Int.cast_min,Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_mul,
      Int.cast_ofNat,mul_right_comm (M:ℝ) (J₀:ℝ)]
    rcases le_or_gt N 0 with hn|hn
    · exact concave_part (by exact_mod_cast hn) hv
    rcases le_or_gt 0 M with hm|hm
    · have hp := hv.1
      exact le_trans (min_le_left ..) (by positivity)
    have h1 : 2*N*J₀ < -M*10000 := lt_of_not_ge (fun h' => h ⟨hn,hm,h'⟩)
    apply le_trans (min_le_right ..)
    apply end_part (by exact_mod_cast hn) _ hv
    rw [← neg_mul]
    exact_mod_cast h1.le

def scaled (i : ℤ) := (i:ℝ)/amp
def money (i : ℤ) := (i:ℝ)/total
def coeff (i : ℤ) := (i:ℝ)/((amp:ℝ)*10^10)

theorem paid (hv : v ∈ Icc (0:ℝ) (Rise.read J₀)) :
    money (quad N M J₀) ≤ coeff N*v^2+coeff M*v := by
  have h0 := hv.2
  rw [Rise.read,le_div_iff₀ (by norm_num)] at h0
  have h1 := minimum (N:=N) (M:=M) (v:=v*10000) ⟨mul_nonneg hv.1 (by norm_num),h0⟩
  unfold money coeff total amp
  push_cast
  linarith only [h1]

theorem estimated {k : ℤ} (hi : |coord N| ≤ 8) :
    coeff (weigh (downPdf N) (upPdf N) k) ≤ bell (coord N)*scaled k := by
  have hh := pdf_box hi
  unfold coeff weigh scaled
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul]
  have hp : (0:ℝ) < amp := by norm_num [amp]
  rw [div_le_iff₀ (by positivity)]
  rw [show bell (coord N)*((k:ℝ)/amp)*((amp:ℝ)*10^10)= bell (coord N)*k*10^10 by field_simp]
  unfold pdf at hh
  rcases le_total (k:ℝ) 0 with h|h
  · apply le_trans (min_le_right ..)
    linarith only [mul_le_mul_of_nonpos_right hh.2 h]
  apply le_trans (min_le_left ..)
  linarith only [mul_le_mul_of_nonneg_right hh.1 h]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInPoly -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def u2 (x : ℝ) := x^2+1
def u3 (x : ℝ) := x^3+3*x
def u4 (x : ℝ) := x^4+3
def h2 (x : ℝ) := x^2-1
def h3 (x : ℝ) := x^3-3*x
def h4 (x : ℝ) := x^4-6*x^2+3

def weight (k u z : ℝ) := -z*(1+z/5)*(k-u*z)
def wd (k u z : ℝ) := -k+(2*u-0.4*k)*z+0.6*u*z^2
def wdd (k u z : ℝ) := 2*u-0.4*k+1.2*u*z
def w0 (k u n : ℝ) := (k+u*n)*n
def w1 (k u n : ℝ) := k+3*u*n
def w2 (k u : ℝ) := 0.4*k+4*u
def w3 (u : ℝ) := 1.2*u
def pay2 (k u m n : ℝ) := w2 k u+2*m*w1 k u n+u2 m*w0 k u n
def pay3 (k u m n : ℝ) := w3 u+3*m*w2 k u+3*u2 m*w1 k u n+u3 m*w0 k u n

def highS (s : ℝ) := |s| + 0.05
def highZ (z : ℝ) := |z| + 0.025

def aPoly (s k u z : ℝ) :=
  h2 s/2-weight k u z-(u4 (highS s)+pay2 k u (highS s) (highZ z))/6400

def bPoly (s t e k u z g : ℝ) :=
  e*(-(2*s+t*h2 s)+wd k u z-(s+g)*weight k u z) -
    (6*u3 (highS s)+1.2*u4 (highS s)+pay3 k u (highS s) (highZ z)+g*pay2 k u (highS s) (highZ z))/6400

def aBase (h z : ℝ) := h*z-|h| * u3 (highZ z)/6400
def bBase (e h z : ℝ) := -2*e*h-2*|h| * u2 (highZ z)/6400

theorem cast_abs (i : ℤ) : (((i.natAbs:Int):ℤ):ℝ) = |(i:ℝ)| := by
  rw [Int.natCast_natAbs,Int.cast_abs]

theorem poly_a (s k u z : ℤ) :
    scaled (polyA s k u z) = aPoly (size s) (size k) (size u) (size z) := by
  unfold scaled amp polyA p0 dTwo a2 a4 y0 y1 y2
  unfold aPoly size weight h2 u4 highS highZ pay2 w2 w1 w0 u2
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

theorem poly_b (s t e k u z g : ℤ) :
    scaled (polyB s t e k u z g) =
      bPoly (size s) (size t) (e:ℝ) (size k) (size u) (size z) (size g) := by
  unfold scaled amp polyB p0 p1 dThree dTwo a2 a3 a4 y0 y1 y2 y3
  unfold bPoly size weight wd h2 highS highZ pay2 pay3 w3 w2 w1 w0 u2 u3 u4
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

theorem base_a (h z : ℤ) :
    scaled (baseA h z) = aBase (size h) (size z) := by
  unfold scaled amp baseA a3 aBase u3 highZ size
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

theorem base_b (e h z : ℤ) :
    scaled (baseB e h z) = bBase (e:ℝ) (size h) (size z) := by
  unfold scaled amp baseB a2 bBase u2 highZ size
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

end Wits.Gaussian.Local.Low.Incoming
end
end
