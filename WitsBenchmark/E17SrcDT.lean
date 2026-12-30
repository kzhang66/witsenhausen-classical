/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.E17SrcData
public import WitsBenchmark.E17SrcBase

public import WitsBenchmark.E17LightNum




/- Source module: E17SrcRun -/
@[expose] public section

/-! The kernel checks the 18,561 steps of the source table. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
set_option autoImplicit false
set_option maxRecDepth 100000

/-- `n` steps from entry `k` on. -/
def runs : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,k => stepOK (wt k) (jt k) (wt (k+1)) (jt (k+1)) k && runs n (k+1)
/-- `m` blocks of 128 steps from entry `k` on. -/
def blocks : ℕ → ℕ → Bool
  | 0,_ => true
  | m+1,k => runs 128 k && blocks m (k+128)

theorem runs_ok : ∀ (n k : ℕ), runs n k = true → ∀ i, k ≤ i → i < k+n →
    stepOK (wt i) (jt i) (wt (i+1)) (jt (i+1)) i = true
  | 0,k,_,i,h₁,h₂ => absurd h₂ (by omega)
  | n+1,k,h,i,h₁,h₂ => by
    simp only [runs,Bool.and_eq_true] at h
    rcases h₁.eq_or_lt with rfl|h₃
    · exact h.1
    exact runs_ok n (k+1) h.2 i h₃ (by omega)
theorem blocks_ok : ∀ (m k : ℕ), blocks m k = true → ∀ i, k ≤ i → i < k+128*m →
    stepOK (wt i) (jt i) (wt (i+1)) (jt (i+1)) i = true
  | 0,k,_,i,h₁,h₂ => absurd h₂ (by omega)
  | m+1,k,h,i,h₁,h₂ => by
    simp only [blocks,Bool.and_eq_true] at h
    rcases lt_or_ge i (k+128) with h₃|h₃
    · exact runs_ok 128 k h.1 i h₁ h₃
    exact blocks_ok m (k+128) h.2 i h₃ (by omega)

theorem b₀ : blocks 48 0 = true := by decide +kernel
theorem b₁ : blocks 48 6144 = true := by decide +kernel
theorem b₂ : blocks 49 12288 = true := by decide +kernel
theorem b₃ : runs 1 18560 = true := by decide +kernel

theorem table_ok : Steps wt jt where
  w₀ := by decide +kernel
  j₀ := by decide +kernel
  step k hk := by
    rcases lt_or_ge k 6144 with h|h
    · exact blocks_ok _ _ b₀ k (Nat.zero_le _) (by omega)
    rcases lt_or_ge k 12288 with h'|h'
    · exact blocks_ok _ _ b₁ k h (by omega)
    rcases lt_or_ge k 18560 with h''|h''
    · exact blocks_ok _ _ b₂ k h' (by omega)
    exact runs_ok _ _ b₃ k h'' (by omega)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
end

/- Source module: E17SrcCell -/
@[expose] public section

/-! E.17, light route: integer bounds for the mean and the variance of the source on a cell, read from
the proved table of `E17SrcRun`. A cell has its right end at `i/400` and width `j/400`. With `m` the
mean, `l` the left end and `w` the width: `m = 25 (om l - om c)/∫om`, `V = 25 - m (m-l) - 25 w om(c)/∫om`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Outer Outer.Debit
open Wits.Gaussian.V14.Outer (integrate_density interval_mass_pos)
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {a b c l p w x y g : ℝ} {A B G i j n z : ℤ}

/-! ### The real formulas -/
theorem dens_om (x : ℝ) : dens classical x = dens classical 0*om x := by
  rw [Geo.dens_exp (p:=classical) rfl x,Geo.dens_exp (p:=classical) rfl 0]
  unfold om
  rw [show (-(1/50)*(0:ℝ)^2) = 0 by ring,Real.exp_zero,mul_one]
  congr 2
  ring
theorem dens_zero_pos : 0 < dens classical 0 := gaussianPDFReal_pos _ _ _ classical.Vpos

theorem mass_in (h : a < b) : Source.mass classical a b = dens classical 0*In a b := by
  have h₁ : (∫ x in a..b, dens classical x) = Source.mass classical a b := by
    have := integrate_density classical (fun _ => 1) h.le
    simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one] at this
    exact this.symm
  rw [←h₁,In,←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => dens_om x
theorem mass_tail (h : a < b) : Geo.tail classical a-Geo.tail classical b = dens classical 0*In a b := by
  rw [←mass_in h,Source.mass,Geo.span classical h.le]

theorem mean_real (h : a < b) : meanX classical a b = 25*(om a-om b)/In a b := by
  rw [mean_formula (p:=classical) rfl h,mass_tail h,dens_om a,dens_om b,
    show 25*(dens classical 0*om a-dens classical 0*om b) = dens classical 0*(25*(om a-om b)) by ring,
    mul_div_mul_left _ _ dens_zero_pos.ne']
theorem var_real (h : a < b) : Source.variance classical a b =
    25-meanX classical a b*(meanX classical a b-a)-25*(b-a)*om b/In a b := by
  have hi := in_pos h
  have e : 25*(a*dens classical a-b*dens classical b)/(Geo.tail classical a-Geo.tail classical b) =
      a*meanX classical a b-25*(b-a)*om b/In a b := by
    rw [mean_real h,mass_tail h,dens_om a,dens_om b,
      show 25*(a*(dens classical 0*om a)-b*(dens classical 0*om b)) =
        dens classical 0*(25*(a*om a-b*om b)) by ring,mul_div_mul_left _ _ dens_zero_pos.ne']
    field_simp
    ring
  rw [variance_formula (p:=classical) rfl h,e]
  ring

/-! ### Rounding -/
def gdown (z : ℤ) : ℤ := z/5242880
def gupp (z : ℤ) : ℤ := cup z 5242880
theorem gdown_le (z : ℤ) : gz (gdown z) ≤ rd z := by
  have h := floor_le (n:=z) (d:=5242880) (by norm_num)
  unfold gz gdown rd
  push_cast at h
  linarith only [h]
theorem le_gupp (z : ℤ) : rd z ≤ gz (gupp z) := by
  have h := le_cup (n:=z) (d:=5242880) (by norm_num)
  unfold gz gupp rd
  push_cast at h
  linarith only [h]
theorem gz_rd (k : ℤ) : gz k = rd (k*5242880) := by
  unfold gz rd
  push_cast
  ring

def gm (G : ℤ) : ℤ := G-G/8388608-1
def gp (G : ℤ) : ℤ := G+G/8388608+1
def er (E : ℤ) : ℤ := E/134217728+1
def qHi (n G : ℤ) : ℤ := cup n (if 0 ≤ n then gm G else gp G)
def qLo (n G : ℤ) : ℤ := n/(if 0 ≤ n then gp G else gm G)

theorem qHi_ok (h₀ : 0 < gm G) (h₁ : (gm G:ℝ) ≤ g) (h₂ : g ≤ gp G) (hx : x ≤ n) : x/g ≤ (qHi n G:ℤ) := by
  have hm : (0:ℝ) < gm G := by exact_mod_cast h₀
  have hg := hm.trans_le h₁
  have hp := hg.trans_le h₂
  unfold qHi
  refine (div_le_div_of_nonneg_right hx hg.le).trans ?_
  split_ifs with hn
  · refine le_trans ?_ (le_cup h₀)
    exact div_le_div_of_nonneg_left (by exact_mod_cast hn) hm h₁
  refine le_trans ?_ (le_cup (by exact_mod_cast hp))
  have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hn).le
  rw [div_le_div_iff₀ hg hp]
  exact mul_le_mul_of_nonpos_left h₂ hn'
theorem qLo_ok (h₀ : 0 < gm G) (h₁ : (gm G:ℝ) ≤ g) (h₂ : g ≤ gp G) (hx : (n:ℝ) ≤ x) : (qLo n G:ℤ) ≤ x/g := by
  have hm : (0:ℝ) < gm G := by exact_mod_cast h₀
  have hg := hm.trans_le h₁
  have hp := hg.trans_le h₂
  unfold qLo
  refine le_trans ?_ (div_le_div_of_nonneg_right hx hg.le)
  split_ifs with hn
  · refine (floor_le (by exact_mod_cast hp)).trans ?_
    exact div_le_div_of_nonneg_left (by exact_mod_cast hn) hg h₂
  refine (floor_le h₀).trans ?_
  have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hn).le
  rw [div_le_div_iff₀ hm hg]
  exact mul_le_mul_of_nonpos_left h₁ hn'

theorem part_lt (hE : 0 ≤ A) : (A:ℝ)/134217728 ≤ (er A:ℤ) := by
  have h : A < (A/134217728+1)*134217728 := by omega
  have h' : (A:ℝ) < ((A/134217728+1:ℤ):ℝ)*134217728 := by exact_mod_cast h
  unfold er
  linarith only [h']
/-- A table weight and its true value. -/
theorem weight_near {r : ℝ} (h₀ : 0 ≤ r) (h₁ : (1-1/2^28)*r ≤ A) (h₂ : (A:ℝ) ≤ (1+1/2^28)*r) :
    0 ≤ A ∧ |(A:ℝ)-r| ≤ (A:ℝ)/134217728 := by
  have hA : (0:ℝ) ≤ A := le_trans (mul_nonneg (by norm_num) h₀) h₁
  refine ⟨by exact_mod_cast hA,abs_le.mpr ⟨?_,?_⟩⟩ <;>
  · norm_num at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₀]
theorem mass_near (h₀ : 0 ≤ g) (h₁ : (1-1/2^24)*g ≤ G) (h₂ : (G:ℝ) ≤ (1+1/2^24)*g) :
    (gm G:ℝ) ≤ g ∧ g ≤ gp G := by
  have hG : (0:ℝ) ≤ G := le_trans (mul_nonneg (by norm_num) h₀) h₁
  have h : G < (G/8388608+1)*8388608 := by omega
  have h' : (G:ℝ) < (((G/8388608:ℤ):ℝ)+1)*8388608 := by exact_mod_cast h
  unfold gm gp
  push_cast
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂,h',h₀,hG]

/-! ### Mean -/
def mHi (A B G : ℤ) : ℤ := qHi (52428800000*(A-B+er (A+B))) G
def mLo (A B G : ℤ) : ℤ := qLo (52428800000*(A-B-er (A+B))) G
def pLo (x y l : ℤ) : ℤ := if 0 ≤ x then dn x (max 0 (x-l)) else dn x (y-l)
def pHi (x y l : ℤ) : ℤ := if 0 ≤ y then up y (y-l) else up y (max 0 (x-l))
def cellHi (i j A B G : ℤ) : ℤ :=
  52428800000-pLo (mLo A B G) (mHi A B G) ((i-j)*5242880)-qLo (131072000*j*(B-er B)) G
def cellLo (i j A B G : ℤ) : ℤ :=
  52428800000-pHi (mLo A B G) (mHi A B G) ((i-j)*5242880)-qHi (131072000*j*(B+er B)) G

theorem prod_lo {X Y L : ℤ} {m t : ℝ} (h₁ : rd X ≤ m) (h₂ : m ≤ rd Y) (ht : 0 ≤ t) (e : t = m-rd L) :
    rd (pLo X Y L) ≤ m*t := by
  unfold pLo
  split_ifs with h
  · refine (rd_dn _ _).trans (mul_le_mul h₁ ?_ ?_ ((rd_nonneg h).trans h₁))
    · rw [rd_max,rd_sub]
      exact max_le (by simpa [rd] using ht) (by rw [e];linarith only [h₁])
    exact rd_nonneg (le_max_left _ _)
  have h₃ : rd X ≤ 0 := by simpa [rd] using rd_mono (not_le.mp h).le
  refine (rd_dn _ _).trans ((mul_le_mul_of_nonpos_left ?_ h₃).trans (mul_le_mul_of_nonneg_right h₁ ht))
  rw [rd_sub,e]
  linarith only [h₂]
theorem prod_hi {X Y L : ℤ} {m t : ℝ} (h₁ : rd X ≤ m) (h₂ : m ≤ rd Y) (ht : 0 ≤ t) (e : t = m-rd L) :
    m*t ≤ rd (pHi X Y L) := by
  unfold pHi
  split_ifs with h
  · refine le_trans (mul_le_mul h₂ ?_ ht (rd_nonneg h)) (rd_up _ _)
    rw [rd_sub,e]
    linarith only [h₂]
  have h₃ : rd Y ≤ 0 := by simpa [rd] using rd_mono (not_le.mp h).le
  refine (mul_le_mul_of_nonneg_right h₂ ht).trans ((mul_le_mul_of_nonpos_left ?_ h₃).trans (rd_up _ _))
  rw [rd_max,rd_sub]
  exact max_le (by simpa [rd] using ht) (by rw [e];linarith only [h₁])

/-- The three table numbers of a cell. -/
def wA (i j : ℤ) : ℤ := Wz wt (i-j)
def wB (i : ℤ) : ℤ := Wz wt i
def wG (i j : ℤ) : ℤ := Jz jt i-Jz jt (i-j)
def inside (i j G : ℤ) : Bool := decide (0 < j ∧ -18561 ≤ i-j ∧ i ≤ 18561 ∧ 0 < gm G)

/-- Everything about one cell of the grid. -/
theorem cell_ok (h : inside i j (wG i j) = true) :
    gz (i-j) < gz i ∧
    (rd (mLo (wA i j) (wB i) (wG i j)) ≤ meanX classical (gz (i-j)) (gz i) ∧
      meanX classical (gz (i-j)) (gz i) ≤ rd (mHi (wA i j) (wB i) (wG i j))) ∧
    rd (cellLo i j (wA i j) (wB i) (wG i j)) ≤ Source.variance classical (gz (i-j)) (gz i) ∧
    Source.variance classical (gz (i-j)) (gz i) ≤ rd (cellHi i j (wA i j) (wB i) (wG i j)) := by
  simp only [inside,decide_eq_true_eq] at h
  obtain ⟨hj,h₁,h₂,h₃⟩ := h
  have hl : gz (i-j) < gz i := by
    have : ((i-j:ℤ):ℝ) < i := by exact_mod_cast (by omega : i-j < i)
    unfold gz
    linarith only [this]
  obtain ⟨a₁,a₂⟩ := wz_ok table_ok (k:=i-j) (abs_le.mpr ⟨h₁,by omega⟩)
  obtain ⟨b₁,b₂⟩ := wz_ok table_ok (k:=i) (abs_le.mpr ⟨by omega,h₂⟩)
  obtain ⟨g₁,g₂⟩ := jz_ok table_ok (l:=i-j) (k:=i) (by omega) h₁ h₂
  change _ ≤ (wA i j:ℝ) at a₁
  change (wA i j:ℝ) ≤ _ at a₂
  change _ ≤ (wB i:ℝ) at b₁
  change (wB i:ℝ) ≤ _ at b₂
  change _ ≤ (wG i j:ℝ) at g₁
  change (wG i j:ℝ) ≤ _ at g₂
  have hi := in_pos hl
  have oa := om_pos (gz (i-j))
  have ob := om_pos (gz i)
  have S : (0:ℝ) < 2^110 := by positivity
  have e₁ : meanX classical (gz (i-j)) (gz i)*2097152000 =
      52428800000*(2^110*om (gz (i-j))-2^110*om (gz i))/(2^110*In (gz (i-j)) (gz i)) := by
    rw [mean_real hl,show 52428800000*(2^110*om (gz (i-j))-2^110*om (gz i)) =
      2^110*(25*(om (gz (i-j))-om (gz i))*2097152000) by ring,mul_div_mul_left _ _ S.ne']
    ring
  have e₂ : 25*(gz i-gz (i-j))*om (gz i)/In (gz (i-j)) (gz i)*2097152000 =
      131072000*j*(2^110*om (gz i))/(2^110*In (gz (i-j)) (gz i)) := by
    have : gz i-gz (i-j) = (j:ℝ)/400 := by unfold gz;push_cast;ring
    rw [this,show 131072000*(j:ℝ)*(2^110*om (gz i)) = 2^110*(131072000*(j:ℝ)*om (gz i)) by ring,
      mul_div_mul_left _ _ S.ne']
    ring
  have vr := var_real hl
  have mi := mean_inside (p:=classical) rfl hl
  have hj' : (0:ℝ) ≤ j := by exact_mod_cast hj.le
  obtain ⟨A₀,A₁⟩ := weight_near (mul_pos S oa).le a₁ a₂
  obtain ⟨B₀,B₁⟩ := weight_near (mul_pos S ob).le b₁ b₂
  obtain ⟨G₁,G₂⟩ := mass_near (mul_pos S hi).le g₁ g₂
  generalize wA i j = A at *
  generalize wB i = B at *
  generalize wG i j = G at *
  generalize 2^110*om (gz (i-j)) = a at *
  generalize 2^110*om (gz i) = b at *
  generalize 2^110*In (gz (i-j)) (gz i) = g at *
  generalize 25*(gz i-gz (i-j))*om (gz i)/In (gz (i-j)) (gz i) = t at *
  generalize meanX classical (gz (i-j)) (gz i) = m at *
  have E₁ := part_lt (add_nonneg A₀ B₀)
  have E₂ := part_lt B₀
  push_cast at E₁
  rw [abs_le] at A₁ B₁
  have U : (0:ℝ) < 2097152000 := by norm_num
  have M₁ : rd (mLo A B G) ≤ m := by
    unfold rd mLo
    rw [div_le_iff₀ U,e₁]
    refine qLo_ok h₃ G₁ G₂ ?_
    push_cast
    linarith only [E₁,A₁.1,A₁.2,B₁.1,B₁.2]
  have M₂ : m ≤ rd (mHi A B G) := by
    unfold rd mHi
    rw [le_div_iff₀ U,e₁]
    refine qHi_ok h₃ G₁ G₂ ?_
    push_cast
    linarith only [E₁,A₁.1,A₁.2,B₁.1,B₁.2]
  have T₁ : rd (qLo (131072000*j*(B-er B)) G) ≤ t := by
    unfold rd
    rw [div_le_iff₀ U,e₂]
    refine qLo_ok h₃ G₁ G₂ ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [E₂,B₁.1,B₁.2]) (by positivity)
  have T₂ : t ≤ rd (qHi (131072000*j*(B+er B)) G) := by
    unfold rd
    rw [le_div_iff₀ U,e₂]
    refine qHi_ok h₃ G₁ G₂ ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [E₂,B₁.1,B₁.2]) (by positivity)
  have hs : 0 ≤ m-gz (i-j) := by linarith only [mi.1]
  have P₁ := prod_lo M₁ M₂ hs (by rw [gz_rd])
  have P₂ := prod_hi M₁ M₂ hs (by rw [gz_rd])
  have k₂₅ : rd 52428800000 = 25 := by norm_num [rd]
  refine ⟨hl,⟨M₁,M₂⟩,?_,?_⟩
  · unfold cellLo
    rw [rd_sub,rd_sub,k₂₅,vr]
    linarith only [P₂,T₂]
  unfold cellHi
  rw [rd_sub,rd_sub,k₂₅,vr]
  linarith only [P₁,T₁]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
end

/- Source module: E17LightDens -/
@[expose] public section

/-! E.17, light route: the source density on the grid, and exact integer bounds for the mean, the
variance and the excess of a source cell. Everything is one common scale `κ`, which cancels. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {t : Tabs} {A B X c z : ℤ} {a b p q x y : ℝ}

/-- The density of the source on the grid `k/2000`, in the scale of the survival table. -/
structure DT where
  flo : ℤ → ℤ
  fhi : ℤ → ℤ
  tot : ℤ

structure DT.OK (t : Tabs) (d : DT) : Prop where
  ok : ∃ κ : ℝ, 0 < κ ∧ κ ≤ d.tot ∧ ∀ k : ℤ,
    ((t.qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ t.qhi k) ∧
    ((d.flo k:ℝ) ≤ κ*dens classical ((k:ℝ)/2000) ∧ κ*dens classical ((k:ℝ)/2000) ≤ d.fhi k)

/-- A grid position. -/
def gr (k : ℤ) : ℝ := (k:ℝ)/2000

theorem gr_rd (k : ℤ) : gr k = rd (k*1048576) := by unfold gr rd;push_cast;ring
theorem gr_lt (h : A < B) : gr A < gr B := by
  have h' : (A:ℝ) < B := by exact_mod_cast h
  unfold gr
  exact div_lt_div_of_pos_right h' (by norm_num)
theorem gr_sub (A B : ℤ) : gr (A-B) = gr A-gr B := by unfold gr;push_cast;ring

/-! ### A quotient of two enclosed numbers -/
/-- Upper bound of `n/d` for `n ≤ N`, `Dl ≤ d ≤ Dh`. -/
def «over» (N Dl Dh : ℤ) : ℤ := cup N (if 0 ≤ N then Dl else Dh)
def under (N Dl Dh : ℤ) : ℤ := N/(if 0 ≤ N then Dh else Dl)

theorem quot_neg {n c d : ℝ} (hn : n ≤ 0) (h₀ : 0 < c) (h : c ≤ d) : n/c ≤ n/d := by
  rw [div_le_div_iff₀ h₀ (h₀.trans_le h)]
  exact mul_le_mul_of_nonpos_left h hn

theorem over_ok {N Dl Dh : ℤ} {n d : ℝ} (hn : n ≤ N) (h₀ : 0 < Dl) (h₁ : (Dl:ℝ) ≤ d) (h₂ : d ≤ Dh) :
    n/d ≤ («over» N Dl Dh:ℤ) := by
  have p₀ : (0:ℝ) < Dl := by exact_mod_cast h₀
  have p₁ := p₀.trans_le h₁
  have p₂ : (0:ℝ) < Dh := p₁.trans_le h₂
  have p₃ : 0 < Dh := by exact_mod_cast p₂
  refine (div_le_div_of_nonneg_right hn p₁.le).trans ?_
  unfold «over»
  split_ifs with h
  · have h' : (0:ℝ) ≤ N := by exact_mod_cast h
    exact (div_le_div_of_nonneg_left h' p₀ h₁).trans (le_cup h₀)
  have h' : (N:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
  exact (quot_neg h' p₁ h₂).trans (le_cup p₃)

theorem under_ok {N Dl Dh : ℤ} {n d : ℝ} (hn : (N:ℝ) ≤ n) (h₀ : 0 < Dl) (h₁ : (Dl:ℝ) ≤ d) (h₂ : d ≤ Dh) :
    ((under N Dl Dh:ℤ):ℝ) ≤ n/d := by
  have p₀ : (0:ℝ) < Dl := by exact_mod_cast h₀
  have p₁ := p₀.trans_le h₁
  have p₂ : (0:ℝ) < Dh := p₁.trans_le h₂
  have p₃ : 0 < Dh := by exact_mod_cast p₂
  refine le_trans ?_ (div_le_div_of_nonneg_right hn p₁.le)
  unfold under
  split_ifs with h
  · have h' : (0:ℝ) ≤ N := by exact_mod_cast h
    exact (floor_le p₃).trans (div_le_div_of_nonneg_left h' p₁ h₂)
  have h' : (N:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
  exact (floor_le h₀).trans (quot_neg h' p₀ h₁)

/-! ### Mean and variance of a grid cell -/
def mdl (t : Tabs) (A B : ℤ) : ℤ := t.qlo A-t.qhi B
def mdh (t : Tabs) (A B : ℤ) : ℤ := t.qhi A-t.qlo B
def meanUp (t : Tabs) (d : DT) (A B : ℤ) : ℤ := «over» (52428800000*(d.fhi A-d.flo B)) (mdl t A B) (mdh t A B)
def meanDn (t : Tabs) (d : DT) (A B : ℤ) : ℤ := under (52428800000*(d.flo A-d.fhi B)) (mdl t A B) (mdh t A B)

theorem rd_unit (z : ℤ) {y : ℝ} : y ≤ rd z ↔ 2097152000*y ≤ z := by
  unfold rd
  rw [le_div_iff₀ (by norm_num),mul_comm]
theorem unit_rd (z : ℤ) {y : ℝ} : rd z ≤ y ↔ (z:ℝ) ≤ 2097152000*y := by
  unfold rd
  rw [div_le_iff₀ (by norm_num),mul_comm]

theorem cell_mean {d : DT} (hd : DT.OK t d) (hab : A < B) (h : 0 < mdl t A B) :
    rd (meanDn t d A B) ≤ meanX classical (gr A) (gr B) ∧
    meanX classical (gr A) (gr B) ≤ rd (meanUp t d A B) := by
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := hk A
  obtain ⟨⟨b₁,b₂⟩,b₃,b₄⟩ := hk B
  have hl := gr_lt hab
  change (t.qlo A:ℝ) ≤ κ*Q₀ (gr A) at a₁
  change κ*Q₀ (gr A) ≤ t.qhi A at a₂
  change (d.flo A:ℝ) ≤ κ*dens classical (gr A) at a₃
  change κ*dens classical (gr A) ≤ d.fhi A at a₄
  change (t.qlo B:ℝ) ≤ κ*Q₀ (gr B) at b₁
  change κ*Q₀ (gr B) ≤ t.qhi B at b₂
  change (d.flo B:ℝ) ≤ κ*dens classical (gr B) at b₃
  change κ*dens classical (gr B) ≤ d.fhi B at b₄
  have d₁ : ((mdl t A B:ℤ):ℝ) ≤ κ*(Q₀ (gr A)-Q₀ (gr B)) := by
    unfold mdl;push_cast;linarith only [a₁,b₂]
  have d₂ : κ*(Q₀ (gr A)-Q₀ (gr B)) ≤ (mdh t A B:ℤ) := by
    unfold mdh;push_cast;linarith only [a₂,b₁]
  have e : 2097152000*meanX classical (gr A) (gr B) =
      (52428800000*(κ*dens classical (gr A)-κ*dens classical (gr B)))/(κ*(Q₀ (gr A)-Q₀ (gr B))) := by
    rw [mean_formula (p:=classical) rfl hl,show 52428800000*(κ*dens classical (gr A)-κ*dens classical (gr B)) =
      κ*(52428800000*(dens classical (gr A)-dens classical (gr B))) by ring,mul_div_mul_left _ _ hκ.ne']
    ring
  constructor
  · rw [unit_rd,e]
    apply under_ok _ h d₁ d₂
    push_cast
    linarith only [a₃,b₄]
  rw [rd_unit,e]
  apply over_ok _ h d₁ d₂
  push_cast
  linarith only [a₄,b₃]

/-- `k` times the density: the sign of `k` selects the side of the table. -/
def liftUp (d : DT) (k : ℤ) : ℤ := k*(if 0 ≤ k then d.fhi k else d.flo k)
def liftDn (d : DT) (k : ℤ) : ℤ := k*(if 0 ≤ k then d.flo k else d.fhi k)
def varUp (t : Tabs) (d : DT) (A B : ℤ) : ℤ :=
  52428800000+«over» (26214400*(liftUp d A-liftDn d B)) (mdl t A B) (mdh t A B)-
    (let m := max 0 (max (meanDn t d A B) (-meanUp t d A B));m*m/2097152000)
def varDn (t : Tabs) (d : DT) (A B : ℤ) : ℤ :=
  52428800000+under (26214400*(liftDn d A-liftUp d B)) (mdl t A B) (mdh t A B)-
    (let m := max (-meanDn t d A B) (meanUp t d A B);cup (m*m) 2097152000)

theorem lift_ok {d : DT} {κ : ℝ} {k : ℤ} (h : (d.flo k:ℝ) ≤ κ*dens classical (gr k) ∧
    κ*dens classical (gr k) ≤ d.fhi k) :
    ((liftDn d k:ℤ):ℝ) ≤ 2000*(κ*(gr k*dens classical (gr k))) ∧
    2000*(κ*(gr k*dens classical (gr k))) ≤ (liftUp d k:ℤ) := by
  have e : 2000*(κ*(gr k*dens classical (gr k))) = k*(κ*dens classical (gr k)) := by unfold gr;ring
  rw [e]
  unfold liftDn liftUp
  split_ifs with hk
  · have h' : (0:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h.1 h',mul_le_mul_of_nonneg_left h.2 h'⟩
  have h' : (k:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
  push_cast
  exact ⟨mul_le_mul_of_nonpos_left h.2 h',mul_le_mul_of_nonpos_left h.1 h'⟩

theorem cell_variance {d : DT} (hd : DT.OK t d) (hab : A < B) (h : 0 < mdl t A B) :
    rd (varDn t d A B) ≤ Outer.Debit.Source.variance classical (gr A) (gr B) ∧
    Outer.Debit.Source.variance classical (gr A) (gr B) ≤ rd (varUp t d A B) := by
  obtain ⟨m₁,m₂⟩ := cell_mean hd hab h
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,ha⟩ := hk A
  obtain ⟨⟨b₁,b₂⟩,hb⟩ := hk B
  obtain ⟨a₃,a₄⟩ := lift_ok ha
  obtain ⟨b₃,b₄⟩ := lift_ok hb
  have hl := gr_lt hab
  change (t.qlo A:ℝ) ≤ κ*Q₀ (gr A) at a₁
  change κ*Q₀ (gr A) ≤ t.qhi A at a₂
  change (t.qlo B:ℝ) ≤ κ*Q₀ (gr B) at b₁
  change κ*Q₀ (gr B) ≤ t.qhi B at b₂
  have d₁ : ((mdl t A B:ℤ):ℝ) ≤ κ*(Q₀ (gr A)-Q₀ (gr B)) := by
    unfold mdl;push_cast;linarith only [a₁,b₂]
  have d₂ : κ*(Q₀ (gr A)-Q₀ (gr B)) ≤ (mdh t A B:ℤ) := by
    unfold mdh;push_cast;linarith only [a₂,b₁]
  set M := meanX classical (gr A) (gr B) with hM
  have e : 2097152000*Outer.Debit.Source.variance classical (gr A) (gr B) =
      52428800000+(26214400*(2000*(κ*(gr A*dens classical (gr A)))-2000*(κ*(gr B*dens classical (gr B)))))/
        (κ*(Q₀ (gr A)-Q₀ (gr B)))-2097152000*M^2 := by
    rw [variance_formula (p:=classical) rfl hl,show 26214400*(2000*(κ*(gr A*dens classical (gr A)))-
      2000*(κ*(gr B*dens classical (gr B)))) = κ*(52428800000*(gr A*dens classical (gr A)-
        gr B*dens classical (gr B))) by ring,mul_div_mul_left _ _ hκ.ne',←hM]
    ring
  rw [unit_rd] at m₁
  rw [rd_unit] at m₂
  constructor
  · rw [unit_rd,e]
    have h₁ := under_ok (N:=26214400*(liftDn d A-liftUp d B))
      (n:=26214400*(2000*(κ*(gr A*dens classical (gr A)))-2000*(κ*(gr B*dens classical (gr B)))))
      (by push_cast;linarith only [a₃,b₄]) h d₁ d₂
    have h₂ : 2097152000*M^2 ≤ ((cup ((max (-meanDn t d A B) (meanUp t d A B))*
        (max (-meanDn t d A B) (meanUp t d A B))) 2097152000:ℤ):ℝ) := by
      refine le_trans ?_ (le_cup (by norm_num))
      rw [le_div_iff₀ (by norm_num)]
      have h₃ : |2097152000*M| ≤ ((max (-meanDn t d A B) (meanUp t d A B):ℤ):ℝ) := by
        rw [abs_le]
        push_cast
        exact ⟨by linarith only [m₁,le_max_left (-(meanDn t d A B:ℝ)) (meanUp t d A B:ℝ)],
          m₂.trans (le_max_right _ _)⟩
      have h₄ := mul_self_le_mul_self (abs_nonneg _) h₃
      rw [abs_mul_abs_self] at h₄
      push_cast at h₄ ⊢
      linarith only [h₄]
    unfold varDn
    push_cast at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  rw [rd_unit,e]
  have h₁ := over_ok (N:=26214400*(liftUp d A-liftDn d B))
    (n:=26214400*(2000*(κ*(gr A*dens classical (gr A)))-2000*(κ*(gr B*dens classical (gr B)))))
    (by push_cast;linarith only [a₄,b₃]) h d₁ d₂
  have h₂ : (((max 0 (max (meanDn t d A B) (-meanUp t d A B)))*
      (max 0 (max (meanDn t d A B) (-meanUp t d A B)))/2097152000:ℤ):ℝ) ≤ 2097152000*M^2 := by
    refine (floor_le (by norm_num)).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have h₃ : ((max 0 (max (meanDn t d A B) (-meanUp t d A B)):ℤ):ℝ) ≤ |2097152000*M| := by
      push_cast
      refine max_le (abs_nonneg _) (max_le (m₁.trans (le_abs_self _)) ?_)
      rw [←abs_neg]
      exact (neg_le_neg m₂).trans (le_abs_self _)
    have h₄ := mul_self_le_mul_self (by push_cast;exact le_max_left _ _) h₃
    rw [abs_mul_abs_self] at h₄
    push_cast at h₄ ⊢
    linarith only [h₄]
  unfold varUp
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-! ### The distance from the cut to the mean of its cell -/
/-- Lower bound of the distance for a cut at or above `c` and a width of at least `z`. -/
def armDn (t : Tabs) (d : DT) (c z : ℤ) : ℤ :=
  let B := kdn c
  let A := B-kdn z
  if 0 < kdn z ∧ 0 < mdl t A B then max 0 (B*1048576-meanUp t d A B) else 0
/-- Upper bound for a cut at or below `c` and a width of at most `z`. -/
def armUp (t : Tabs) (d : DT) (c z : ℤ) : ℤ :=
  let B := kup c
  let A := B-kup z
  if 0 < kup z ∧ 0 < mdl t A B then B*1048576-meanDn t d A B else z

theorem arm_dn {d : DT} (hd : DT.OK t d) (hc : rd c ≤ p) (ha : a < p) (hz : rd z ≤ p-a) :
    0 ≤ rd (armDn t d c z) ∧ rd (armDn t d c z) ≤ p-meanX classical a p := by
  have hi := (mean_inside (p:=classical) rfl ha).2
  have r₀ : rd 0 = 0 := by norm_num [rd]
  unfold armDn
  dsimp only
  split_ifs with h
  · refine ⟨rd_nonneg (le_max_left _ _),?_⟩
    rw [rd_max,r₀]
    refine max_le (sub_nonneg.mpr hi.le) ?_
    have hl : kdn c-kdn z < kdn c := by linarith only [h.1]
    have h₁ := mean_moves (p:=classical) rfl (gr_lt hl) ha ((kdn_le c).trans hc) (by
      rw [gr_sub,sub_sub_cancel]
      exact (kdn_le z).trans hz)
    refine le_trans ?_ h₁
    rw [rd_sub,←gr_rd]
    exact sub_le_sub le_rfl (cell_mean hd hl h.2).2
  rw [r₀]
  exact ⟨le_rfl,sub_nonneg.mpr hi.le⟩

theorem arm_up {d : DT} (hd : DT.OK t d) (hc : p ≤ rd c) (ha : a < p) (hz : p-a ≤ rd z) :
    p-meanX classical a p ≤ rd (armUp t d c z) := by
  have hi := (mean_inside (p:=classical) rfl ha).1
  unfold armUp
  dsimp only
  split_ifs with h
  · have hl : kup c-kup z < kup c := by linarith only [h.1]
    have h₁ := mean_moves (p:=classical) rfl ha (gr_lt hl) (hc.trans (le_kup c)) (by
      rw [gr_sub,sub_sub_cancel]
      exact hz.trans (le_kup z))
    refine h₁.trans ?_
    rw [rd_sub,←gr_rd]
    exact sub_le_sub le_rfl (cell_mean hd hl h.2).1
  linarith only [hi,hz]

/-! ### The excess of the source -/
def tauDn (t : Tabs) (d : DT) (c : ℤ) : ℤ := 52428800000*d.flo (kup c)/t.qhi (kup c)-kup c*1048576
def tauUp (t : Tabs) (d : DT) (c : ℤ) : ℤ := cup (52428800000*d.fhi (kdn c)) (t.qlo (kdn c))-kdn c*1048576

theorem excess_ratio {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    τ x = 25*(κ*dens classical x)/(κ*Q₀ x)-x := by
  change 25*(dens classical x/Geo.tail classical x)-x = _
  have : Q₀ x = Geo.tail classical x := rfl
  rw [this,mul_left_comm,mul_div_mul_left _ _ hκ.ne',mul_div_assoc]

theorem tau_dn {d : DT} (hd : DT.OK t d) (h : 0 < t.qhi (kup c)) (hc : p ≤ rd c) (h₀ : 0 ≤ d.flo (kup c)) :
    rd (tauDn t d c) ≤ τ p := by
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := hk (kup c)
  refine le_trans ?_ (excess_mono (p:=classical) rfl (hc.trans (le_kup c)))
  change _ ≤ τ ((kup c:ℝ)/2000)
  rw [excess_ratio hκ]
  have hq : 0 < κ*Q₀ ((kup c:ℝ)/2000) := mul_pos hκ (Geo.tpos _ _)
  have h₁ := rd_floor (n:=52428800000*d.flo (kup c)) h
  have h₂ : ((52428800000*d.flo (kup c):ℤ):ℝ)/((t.qhi (kup c):ℝ)*2097152000) =
      25*(d.flo (kup c):ℝ)/(t.qhi (kup c):ℝ) := by
    push_cast
    rw [show (52428800000:ℝ)*(d.flo (kup c):ℝ)=(25*(d.flo (kup c):ℝ))*2097152000 by ring,
      mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0)]
  rw [h₂] at h₁
  unfold tauDn
  rw [rd_sub,←gr_rd]
  refine sub_le_sub (h₁.trans ?_) le_rfl
  have h₃ : (0:ℝ) ≤ d.flo (kup c) := by exact_mod_cast h₀
  exact div_le_div₀ (by linarith only [h₃,a₃]) (by linarith only [a₃]) hq a₂

theorem tau_up {d : DT} (hd : DT.OK t d) (h : 0 < t.qlo (kdn c)) (hc : rd c ≤ p) :
    τ p ≤ rd (tauUp t d c) := by
  obtain ⟨κ,hκ,_,hk⟩ := hd.ok
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := hk (kdn c)
  refine (excess_mono (p:=classical) rfl ((kdn_le c).trans hc)).trans ?_
  change τ ((kdn c:ℝ)/2000) ≤ _
  rw [excess_ratio hκ]
  have hd₀ : 0 ≤ κ*dens classical ((kdn c:ℝ)/2000) := mul_nonneg hκ.le (gaussianPDFReal_nonneg ..)
  have h₁ := rd_cup (n:=52428800000*d.fhi (kdn c)) h
  have h₂ : ((52428800000*d.fhi (kdn c):ℤ):ℝ)/((t.qlo (kdn c):ℝ)*2097152000) =
      25*(d.fhi (kdn c):ℝ)/(t.qlo (kdn c):ℝ) := by
    push_cast
    rw [show (52428800000:ℝ)*(d.fhi (kdn c):ℝ)=(25*(d.fhi (kdn c):ℝ))*2097152000 by ring,
      mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0)]
  rw [h₂] at h₁
  unfold tauUp
  rw [rd_sub,←gr_rd]
  refine sub_le_sub (le_trans ?_ h₁) le_rfl
  have h₃ : (0:ℝ) < t.qlo (kdn c) := by exact_mod_cast h
  exact div_le_div₀ (by linarith only [hd₀,a₄]) (by linarith only [a₄]) h₃ a₁

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
end

/- Source module: E17SrcTail -/
@[expose] public section

/-! E.17, light route: the survival function and the density of the source on the grid `k/2000`, in one
common scale, read from the proved table of `E17SrcRun` (grid `1/400`, `|x| ≤ 46.4025`). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {a b x y : ℝ} {m k n r : ℤ}

/-! ### The tail in the scale of `om` -/
/-- `∫ om` over the half line above `x`. -/
def tl (x : ℝ) : ℝ := Geo.tail classical x/dens classical 0

theorem tl_pos (x : ℝ) : 0 < tl x := div_pos (Geo.tpos _ _) dens_zero_pos
theorem tl_sub (h : a < b) : tl a-tl b = In a b := by
  unfold tl
  rw [←sub_div,mass_tail h,mul_div_cancel_left₀ _ dens_zero_pos.ne']
theorem tl_anti (h : a ≤ b) : tl b ≤ tl a := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  linarith only [tl_sub h,in_pos h]
theorem tl_neg (x : ℝ) : tl (-x) = 2*tl 0-tl x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have h₁ := tl_sub h
    have h₂ := tl_sub (neg_pos.mpr h)
    have h₃ := in_neg x 0
    rw [neg_zero] at h₃
    linarith only [h₁,h₂,h₃]
  · rw [neg_zero];ring
  have h₁ := tl_sub h
  have h₂ := tl_sub (neg_lt_zero.mpr h)
  have h₃ := in_neg 0 x
  rw [neg_zero] at h₃
  linarith only [h₁,h₂,h₃]

theorem tl_diff (x : ℝ) : HasDerivAt tl (-om x) x := by
  have h := (Geo.tail_diff (p:=classical) rfl x).div_const (dens classical 0)
  refine h.congr_deriv ?_
  rw [dens_om x,neg_div,mul_div_cancel_left₀ _ dens_zero_pos.ne']
theorem tl_small (h : 25 ≤ x) : tl x ≤ om x := by
  have h₁ := Geo.strict_revenue (p:=classical) rfl x
  have h₂ := Geo.tpos classical x
  unfold tl
  rw [div_le_iff₀ dens_zero_pos,mul_comm,←dens_om]
  have h₃ : 25*Geo.tail classical x ≤ x*Geo.tail classical x := mul_le_mul_of_nonneg_right h h₂.le
  linarith only [h₁,h₃]
theorem om_zero_lim : Tendsto om atTop (𝓝 0) := by
  have h := (Geo.dens_decay (p:=classical) rfl).div_const (dens classical 0)
  rw [zero_div] at h
  refine h.congr fun x => ?_
  rw [dens_om x,mul_div_cancel_left₀ _ dens_zero_pos.ne']

/-- Rational bounds of the tail (third and fourth continued fraction). -/
theorem tl_upper (hx : 25 ≤ x) : tl x ≤ om x*(25*(x^2+50)/(x^3+75*x)) := by
  let G : ℝ → ℝ := fun x => tl x-om x*(25*(x^2+50)/(x^3+75*x))
  have hd (y : ℝ) (hy : 25 ≤ y) : HasDerivAt G (om y*(93750/(y^3+75*y)^2)) y := by
    have p₀ : 0 < y := by linarith only [hy]
    have p₁ : 0 < y^3+75*y := by positivity
    have h₁ : HasDerivAt (fun x : ℝ => 25*(x^2+50)) (50*y) y := by
      refine (((hasDerivAt_pow 2 y).add_const 50).const_mul 25).congr_deriv ?_
      norm_num;ring
    have h₂ : HasDerivAt (fun x : ℝ => x^3+75*x) (3*y^2+75) y := by
      refine ((hasDerivAt_pow 3 y).add ((hasDerivAt_id' y).const_mul 75)).congr_deriv ?_
      norm_num
    refine ((tl_diff y).sub ((om_diff y).mul (h₁.div h₂ p₁.ne'))).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have hm : MonotoneOn G (Ici 25) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 25)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y (interior_subset hy)).deriv]
    have := om_pos y
    positivity
  have h : G x ≤ 0 := by
    refine ge_of_tendsto om_zero_lim ?_
    filter_upwards [eventually_ge_atTop x] with b hb
    refine (hm hx (hx.trans hb) hb).trans ((sub_le_self _ ?_).trans (tl_small (hx.trans hb)))
    have p₀ : 0 < b := by linarith only [hx,hb]
    have := om_pos b
    positivity
  have h' : tl x-om x*(25*(x^2+50)/(x^3+75*x)) ≤ 0 := h
  linarith only [h']

theorem tl_lower (hx : 25 ≤ x) : om x*(25*(x^3+125*x)/(x^4+150*x^2+1875)) ≤ tl x := by
  let G : ℝ → ℝ := fun x => om x*(25*(x^3+125*x)/(x^4+150*x^2+1875))-tl x
  have hd (y : ℝ) (hy : 25 ≤ y) : HasDerivAt G (om y*(9375000/(y^4+150*y^2+1875)^2)) y := by
    have p₀ : 0 < y := by linarith only [hy]
    have p₁ : 0 < y^4+150*y^2+1875 := by positivity
    have h₁ : HasDerivAt (fun x : ℝ => 25*(x^3+125*x)) (25*(3*y^2+125)) y := by
      refine (((hasDerivAt_pow 3 y).add ((hasDerivAt_id' y).const_mul 125)).const_mul 25).congr_deriv ?_
      norm_num
    have h₂ : HasDerivAt (fun x : ℝ => x^4+150*x^2+1875) (4*y^3+300*y) y := by
      refine (((hasDerivAt_pow 4 y).add ((hasDerivAt_pow 2 y).const_mul 150)).add_const 1875).congr_deriv ?_
      norm_num;ring
    refine (((om_diff y).mul (h₁.div h₂ p₁.ne')).sub (tl_diff y)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have hm : MonotoneOn G (Ici 25) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 25)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y (interior_subset hy)).deriv]
    have := om_pos y
    positivity
  have h : G x ≤ 0 := by
    refine ge_of_tendsto om_zero_lim ?_
    filter_upwards [eventually_ge_atTop x] with b hb
    refine (hm hx (hx.trans hb) hb).trans ((sub_le_self _ (tl_pos b).le).trans ?_)
    have p₀ : 0 < b := by linarith only [hx,hb]
    refine mul_le_of_le_one_right (om_pos b).le ?_
    rw [div_le_one (by positivity)]
    have h₁ : 25*b^3 ≤ b*b^3 := mul_le_mul_of_nonneg_right (hx.trans hb) (by positivity)
    have h₂ : 25*b ≤ b*b := mul_le_mul_of_nonneg_right (hx.trans hb) p₀.le
    have h₃ : 0 ≤ b^2 := sq_nonneg b
    have e₁ : b*b^3 = b^4 := by ring
    have e₂ : b*b = b^2 := by ring
    linarith only [h₁,h₂,h₃,e₁,e₂]
  have h' : om x*(25*(x^3+125*x)/(x^4+150*x^2+1875))-tl x ≤ 0 := h
  linarith only [h']

/-! ### The end of the table -/
def jEnd : ℤ := 8134473822189166639563769104686872
def eLow : ℤ := 137216400802480
def eHigh : ℤ := 137217579779830
theorem jEnd_eq : Jz jt 18561 = jEnd := by decide +kernel
theorem wEnd_eq : Wz wt 18561 = 257579554195488 := by decide +kernel

theorem end_ok : (eLow:ℝ) ≤ 2^110*tl (gz 18561) ∧ 2^110*tl (gz 18561) ≤ eHigh := by
  obtain ⟨h₁,h₂⟩ := wz_ok table_ok (k:=18561) (by norm_num)
  have ho := om_pos (gz 18561)
  obtain ⟨_,h₃⟩ := weight_near (by positivity) h₁ h₂
  rw [wEnd_eq,abs_le] at h₃
  have g₀ : gz 18561 = 18561/400 := by norm_num [gz]
  have u := tl_upper (x:=gz 18561) (by rw [g₀];norm_num)
  have l := tl_lower (x:=gz 18561) (by rw [g₀];norm_num)
  generalize om (gz 18561) = o at *
  generalize tl (gz 18561) = t at *
  rw [g₀] at u l
  clear h₁ h₂
  unfold eLow eHigh
  push_cast at h₃ ⊢
  norm_num at u l h₃ ⊢
  constructor
  · linarith only [l,h₃.1,h₃.2]
  linarith only [u,h₃.1,h₃.2]

/-! ### Between the grid points -/
theorem exp_quad (h : 0 ≤ y) : Real.exp (-y) ≤ 1-y+y^2/2 := by
  have h₁ := Real.quadratic_le_exp_of_nonneg h
  have h₂ : 0 < 1+y+y^2/2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h₂ h₁).trans ?_
  rw [inv_le_iff_one_le_mul₀ h₂]
  have : (1-y+y^2/2)*(1+y+y^2/2) = 1+y^4/4 := by ring
  rw [this]
  linarith only [show 0 ≤ y^4/4 by positivity]
theorem exp_cube (h₀ : 0 ≤ y) (h₁ : y ≤ 0.004641) : 1-y+y^2/2-y^3/6-1/2^45 ≤ Real.exp (-y) := by
  have h := (abs_le.mp (exp_five h₀ h₁)).1
  linarith only [h,show 0 ≤ y^4/24 by positivity]

theorem om_between (n r : ℤ) :
    om (((5*n+r:ℤ):ℝ)/2000) = om (gz n)*Real.exp (-(((r*(10*n+r):ℤ):ℝ)/200000000)) := by
  unfold om gz
  rw [←Real.exp_add]
  congr 1
  push_cast
  ring

def fUpG (Y w : ℤ) : ℤ := cup (w*(80000000000000000-400000000*Y+Y^2)) 80000000000000000+w/67108864+1
def fDnG (Y w : ℤ) : ℤ :=
  w*(48000000000000000000000000-240000000000000000*Y+600000000*Y^2-Y^3)/48000000000000000000000000-w/67108864-1

theorem between_ok {Y w : ℤ} {o y' : ℝ} (e : y' = (Y:ℝ)/200000000) (hY : 0 ≤ Y) (hY' : Y ≤ 928000) (ho : 0 < o)
    (h₁ : (1-1/2^28)*(2^110*o) ≤ w) (h₂ : (w:ℝ) ≤ (1+1/2^28)*(2^110*o)) :
    (fDnG Y w:ℝ) ≤ 2^110*(o*Real.exp (-y')) ∧ 2^110*(o*Real.exp (-y')) ≤ fUpG Y w := by
  obtain ⟨h₃,h₄⟩ := weight_near (by positivity) h₁ h₂
  rw [abs_le] at h₄
  have w₀ : (0:ℝ) ≤ w := by exact_mod_cast h₃
  have y₀ : 0 ≤ y' := by
    have : (0:ℝ) ≤ Y := by exact_mod_cast hY
    rw [e];positivity
  have y₁ : y' ≤ 0.00464 := by
    have : (Y:ℝ) ≤ 928000 := by exact_mod_cast hY'
    rw [e,div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [this]
  have q₁ := exp_quad y₀
  have q₂ := exp_cube y₀ (y₁.trans (by norm_num))
  have q₃ := Real.exp_pos (-y')
  have q₄ : Real.exp (-y') ≤ 1 := by rw [Real.exp_le_one_iff];linarith only [y₀]
  have w₁ : (w:ℝ)/67108864 ≤ ((w/67108864:ℤ):ℝ)+1 := by
    have : w < (w/67108864+1)*67108864 := by omega
    have : (w:ℝ) < (((w/67108864:ℤ):ℝ)+1)*67108864 := by exact_mod_cast this
    linarith only [this]
  have hY2 : (Y:ℝ) = 200000000*y' := by rw [e];ring
  have m₁ := mul_le_mul_of_nonneg_left q₁ w₀
  have m₂ := mul_le_mul_of_nonneg_left q₂ w₀
  have m₃ : (2^110*o-w)*Real.exp (-y') ≤ w/134217728 := by
    have h : 0 ≤ (w:ℝ)/134217728 := by positivity
    calc _ ≤ (w:ℝ)/134217728*Real.exp (-y') := mul_le_mul_of_nonneg_right (by linarith only [h₄.1]) q₃.le
      _ ≤ _ := mul_le_of_le_one_right h q₄
  have m₄ : (w-2^110*o)*Real.exp (-y') ≤ w/134217728 := by
    have h : 0 ≤ (w:ℝ)/134217728 := by positivity
    calc _ ≤ (w:ℝ)/134217728*Real.exp (-y') := mul_le_mul_of_nonneg_right (by linarith only [h₄.2]) q₃.le
      _ ≤ _ := mul_le_of_le_one_right h q₄
  generalize Real.exp (-y') = E at *
  constructor
  · have f := floor_le (n:=w*(48000000000000000000000000-240000000000000000*Y+600000000*Y^2-Y^3))
      (d:=48000000000000000000000000) (by norm_num)
    have g : ((w*(48000000000000000000000000-240000000000000000*Y+600000000*Y^2-Y^3):ℤ):ℝ)/
        ((48000000000000000000000000:ℤ):ℝ) = w*(1-y'+y'^2/2-y'^3/6) := by
      push_cast
      rw [hY2]
      ring
    rw [g] at f
    unfold fDnG
    push_cast at f ⊢
    norm_num at m₂ m₄ ⊢
    linarith only [f,m₂,m₄,w₁,w₀]
  have f := le_cup (n:=w*(80000000000000000-400000000*Y+Y^2)) (d:=80000000000000000) (by norm_num)
  have g : ((w*(80000000000000000-400000000*Y+Y^2):ℤ):ℝ)/((80000000000000000:ℤ):ℝ) = w*(1-y'+y'^2/2) := by
    push_cast
    rw [hY2]
    ring
  rw [g] at f
  unfold fUpG
  push_cast at f ⊢
  linarith only [f,m₁,m₃,w₁,w₀]

/-! ### The functions for `0 ≤ m ≤ 92805` -/
def turn (n r : ℤ) : ℤ := r*(10*n+r)
def fUpN (n r : ℤ) : ℤ := fUpG (turn n r) (Wz wt n)
def fDnN (n r : ℤ) : ℤ := fDnG (turn n r) (Wz wt n)
def tUpN (n r : ℤ) : ℤ := gp (jEnd-Jz jt n)+eHigh-r*fDnN n r/2000
def tDnN (n r : ℤ) : ℤ := gm (jEnd-Jz jt n)+eLow-cup (r*fUpN n 0) 2000

theorem node_ok (h₀ : 0 ≤ n) (h₁ : n ≤ 18561) (h₂ : 0 ≤ r) (h₃ : r ≤ 4) :
    ((fDnN n r:ℝ) ≤ 2^110*om (((5*n+r:ℤ):ℝ)/2000) ∧ 2^110*om (((5*n+r:ℤ):ℝ)/2000) ≤ fUpN n r) := by
  obtain ⟨a₁,a₂⟩ := wz_ok table_ok (k:=n) (by rwa [abs_of_nonneg h₀])
  rw [om_between]
  have t₀ : 0 ≤ turn n r := by unfold turn;positivity
  have t₁ : turn n r ≤ 928000 := by
    unfold turn
    have : r*(10*n+r) ≤ 4*(10*18561+4) := mul_le_mul h₃ (by omega) (by omega) (by norm_num)
    omega
  exact between_ok (Y:=turn n r) rfl t₀ t₁ (om_pos _) a₁ a₂

theorem om_anti (h₀ : 0 ≤ a) (h : a ≤ b) : om b ≤ om a := by
  unfold om
  refine Real.exp_le_exp.mpr ?_
  have := pow_le_pow_left₀ h₀ h 2
  linarith only [this]
theorem in_flat (h₀ : 0 ≤ a) (h : a ≤ b) : (b-a)*om b ≤ In a b ∧ In a b ≤ (b-a)*om a := by
  have c₁ : (∫ x in a..b, om b) = (b-a)*om b := by simp
  have c₂ : (∫ x in a..b, om a) = (b-a)*om a := by simp
  have hi : IntervalIntegrable om volume a b := om_cont.intervalIntegrable _ _
  constructor
  · rw [←c₁]
    exact intervalIntegral.integral_mono_on h (continuous_const.intervalIntegrable _ _) hi fun x hx =>
      om_anti (h₀.trans hx.1) hx.2
  rw [←c₂]
  exact intervalIntegral.integral_mono_on h hi (continuous_const.intervalIntegrable _ _) fun x hx =>
    om_anti h₀ hx.1

theorem tail_ok (h₀ : 0 ≤ n) (h₁ : n ≤ 18561) (h₂ : 0 ≤ r) (h₃ : r ≤ 4) :
    ((tDnN n r:ℝ) ≤ 2^110*tl (((5*n+r:ℤ):ℝ)/2000) ∧ 2^110*tl (((5*n+r:ℤ):ℝ)/2000) ≤ tUpN n r) := by
  obtain ⟨e₁,e₂⟩ := end_ok
  obtain ⟨g₁,g₂⟩ := jz_ok table_ok (l:=n) (k:=18561) h₁ (by omega) le_rfl
  rw [jEnd_eq] at g₁ g₂
  have hi : 0 ≤ In (gz n) (gz 18561) := by
    refine in_nonneg ?_
    have : (n:ℝ) ≤ 18561 := by exact_mod_cast h₁
    unfold gz
    push_cast
    linarith only [this]
  obtain ⟨G₁,G₂⟩ := mass_near (by positivity) g₁ g₂
  have hg : tl (gz n) = In (gz n) (gz 18561)+tl (gz 18561) := by
    rcases h₁.eq_or_lt with rfl|h
    · have : In (gz 18561) (gz 18561) = 0 := intervalIntegral.integral_same
      rw [this,zero_add]
    have : gz n < gz 18561 := by
      have : (n:ℝ) < 18561 := by exact_mod_cast h
      unfold gz
      push_cast
      linarith only [this]
    linarith only [tl_sub this]
  have p₀ : 0 ≤ gz n := by
    have : (0:ℝ) ≤ n := by exact_mod_cast h₀
    unfold gz;positivity
  have r₀ : (0:ℝ) ≤ r := by exact_mod_cast h₂
  have ex : ((5*n+r:ℤ):ℝ)/2000 = gz n+r/2000 := by unfold gz;push_cast;ring
  have hx : gz n ≤ ((5*n+r:ℤ):ℝ)/2000 := by
    rw [ex]
    linarith only [r₀]
  have hs : tl (((5*n+r:ℤ):ℝ)/2000) = tl (gz n)-In (gz n) (((5*n+r:ℤ):ℝ)/2000) := by
    rcases hx.eq_or_lt with h|h
    · have : In (gz n) (gz n) = 0 := intervalIntegral.integral_same
      rw [←h,this,sub_zero]
    linarith only [tl_sub h]
  obtain ⟨b₁,b₂⟩ := in_flat p₀ hx
  obtain ⟨f₁,_⟩ := node_ok h₀ h₁ h₂ h₃
  obtain ⟨_,f₂⟩ := node_ok (r:=0) h₀ h₁ le_rfl (by norm_num)
  have e₀ : ((5*n+0:ℤ):ℝ)/2000 = gz n := by unfold gz;push_cast;ring
  rw [e₀] at f₂
  have w : ((5*n+r:ℤ):ℝ)/2000-gz n = r/2000 := by rw [ex];ring
  rw [w] at b₁ b₂
  rw [hs,hg]
  generalize ((5*n+r:ℤ):ℝ)/2000 = x at *
  have c₁ := floor_le (n:=r*fDnN n r) (d:=2000) (by norm_num)
  have c₂ := le_cup (n:=r*fUpN n 0) (d:=2000) (by norm_num)
  have k₁ := mul_le_mul_of_nonneg_left f₁ (by positivity : (0:ℝ) ≤ r/2000)
  have k₂ := mul_le_mul_of_nonneg_left f₂ (by positivity : (0:ℝ) ≤ r/2000)
  unfold tDnN tUpN
  push_cast at c₁ c₂ ⊢
  constructor
  · linarith only [G₁,e₁,b₂,c₂,k₂]
  linarith only [G₂,e₂,b₁,c₁,k₁]

/-! ### All positions -/
def fUp (m : ℤ) : ℤ := fUpN (m/5) (m%5)
def fDn (m : ℤ) : ℤ := fDnN (m/5) (m%5)
def tUp (m : ℤ) : ℤ := tUpN (m/5) (m%5)
def tDn (m : ℤ) : ℤ := tDnN (m/5) (m%5)
/-- The scale `κ = 2^110*5*√(2π)`, that is, twice the whole half line, with a relative width `2^-68`. -/
def halfLo : ℤ := 16268947644851398842265889446024042
def halfHi : ℤ := 16268947644851398842291782391998185

theorem spot_ok (h₀ : 0 ≤ m) (h₁ : m ≤ 92805) :
    ((fDn m:ℝ) ≤ 2^110*om ((m:ℝ)/2000) ∧ 2^110*om ((m:ℝ)/2000) ≤ fUp m) ∧
    ((tDn m:ℝ) ≤ 2^110*tl ((m:ℝ)/2000) ∧ 2^110*tl ((m:ℝ)/2000) ≤ tUp m) := by
  have e : 5*(m/5)+m%5 = m := by omega
  have h := node_ok (n:=m/5) (r:=m%5) (by omega) (by omega) (by omega) (by omega)
  have h' := tail_ok (n:=m/5) (r:=m%5) (by omega) (by omega) (by omega) (by omega)
  rw [e] at h h'
  exact ⟨h,h'⟩
theorem tail_half : Geo.tail classical 0 = 1/2 := by
  have hi : Integrable (dens classical) := integrable_gaussianPDFReal ..
  have h₀ : Geo.tail classical 0 = ∫ x in Ioi (0:ℝ), dens classical x := by
    have := Geo.tslide classical 0 0
    simpa only [zero_add] using this
  have h₁ : (∫ x, dens classical x) = 1 := integral_gaussianPDFReal_eq_one 0 classical.Vpos
  have h₂ : (∫ x in Iic (0:ℝ), dens classical x)+(∫ x in Ioi (0:ℝ), dens classical x) = ∫ x, dens classical x :=
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn
  have h₃ : (∫ x in Iic (0:ℝ), dens classical x) = ∫ x in Ioi (0:ℝ), dens classical x := by
    have := integral_comp_neg_Iic (0:ℝ) (dens classical)
    rw [neg_zero] at this
    rw [←this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change dens classical x = dens classical (-x)
    rw [dens_om x,dens_om (-x),om_neg]
  linarith only [h₀,h₁,h₂,h₃]
theorem dens_zero : dens classical 0 = (Real.sqrt (2*Real.pi))⁻¹/5 := by
  rw [Geo.dens_exp (p:=classical) rfl 0]
  simp [unitFactor]
theorem kappa_ok : (halfLo:ℝ) ≤ 2^110/dens classical 0 ∧ 2^110/dens classical 0 ≤ halfHi := by
  have h₁ : 2.50662827463100050241471072 ≤ Real.sqrt (2*Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith only [this]
  have h₂ : Real.sqrt (2*Real.pi) ≤ 2.50662827463100050241870016 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith only [this]
  rw [dens_zero,div_div_eq_mul_div,div_inv_eq_mul]
  unfold halfLo halfHi
  push_cast
  norm_num at h₁ h₂ ⊢
  constructor
  · linarith only [h₁]
  linarith only [h₂]
theorem half_eq : 2^110*(2*tl 0) = 2^110/dens classical 0 := by
  unfold tl
  rw [tail_half]
  ring
theorem half_ok : (halfLo:ℝ) ≤ 2^110*(2*tl 0) ∧ 2^110*(2*tl 0) ≤ halfHi := by
  rw [half_eq]
  exact kappa_ok

def fHi (k : ℤ) : ℤ := fUp (min |k| 92805)
def fLo (k : ℤ) : ℤ := if |k| ≤ 92805 then fDn |k| else 0
def qHiP (m : ℤ) : ℤ := tUp (min m 92805)
def qLoP (m : ℤ) : ℤ := if m ≤ 92805 then tDn m else 0
def QHi (k : ℤ) : ℤ := if 0 ≤ k then qHiP k else halfHi-qLoP (-k)
def QLo (k : ℤ) : ℤ := if 0 ≤ k then qLoP k else halfLo-qHiP (-k)

theorem om_even (x : ℝ) : om |x| = om x := by unfold om;rw [sq_abs]
theorem dens_ok (k : ℤ) : (fLo k:ℝ) ≤ 2^110*om ((k:ℝ)/2000) ∧ 2^110*om ((k:ℝ)/2000) ≤ fHi k := by
  have e : om ((k:ℝ)/2000) = om (((|k|:ℤ):ℝ)/2000) := by
    rw [←om_even ((k:ℝ)/2000),abs_div,Int.cast_abs,abs_of_pos (by norm_num : (0:ℝ) < 2000)]
  rw [e]
  unfold fLo fHi
  have h₀ := abs_nonneg k
  generalize |k| = m at *
  rcases le_or_gt m 92805 with h|h
  · rw [if_pos h,min_eq_left h]
    exact (spot_ok h₀ h).1
  rw [if_neg (not_le.mpr h),min_eq_right h.le]
  have ho := om_pos ((m:ℝ)/2000)
  refine ⟨by push_cast;positivity,le_trans (mul_le_mul_of_nonneg_left (om_anti (by positivity) ?_)
    (by positivity)) (spot_ok (m:=92805) (by norm_num) le_rfl).1.2⟩
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h.le) (by norm_num)
theorem half_line (h₀ : 0 ≤ m) : (qLoP m:ℝ) ≤ 2^110*tl ((m:ℝ)/2000) ∧ 2^110*tl ((m:ℝ)/2000) ≤ qHiP m := by
  unfold qLoP qHiP
  rcases le_or_gt m 92805 with h|h
  · rw [if_pos h,min_eq_left h]
    exact (spot_ok h₀ h).2
  rw [if_neg (not_le.mpr h),min_eq_right h.le]
  have ho := tl_pos ((m:ℝ)/2000)
  refine ⟨by push_cast;positivity,le_trans (mul_le_mul_of_nonneg_left (tl_anti ?_)
    (by positivity)) (spot_ok (m:=92805) (by norm_num) le_rfl).2.2⟩
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h.le) (by norm_num)
theorem line_ok (k : ℤ) : (QLo k:ℝ) ≤ 2^110*tl ((k:ℝ)/2000) ∧ 2^110*tl ((k:ℝ)/2000) ≤ QHi k := by
  unfold QLo QHi
  split_ifs with h
  · exact half_line h
  obtain ⟨h₁,h₂⟩ := half_line (m:=-k) (by omega)
  obtain ⟨h₃,h₄⟩ := half_ok
  have e : tl ((k:ℝ)/2000) = 2*tl 0-tl (((-k:ℤ):ℝ)/2000) := by
    rw [←tl_neg]
    congr 1
    push_cast
    ring
  rw [e]
  push_cast at h₁ h₂ ⊢
  constructor
  · linarith only [h₂,h₃]
  linarith only [h₁,h₄]

def qTot : ℤ := halfHi

/-- The survival function and the density of the source in the common scale `κ`. -/
theorem src_tail : ∃ κ : ℝ, 0 < κ ∧ κ ≤ qTot ∧ ∀ k : ℤ,
    ((QLo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ QHi k) ∧
    ((fLo k:ℝ) ≤ κ*dens classical ((k:ℝ)/2000) ∧ κ*dens classical ((k:ℝ)/2000) ≤ fHi k) := by
  refine ⟨2^110/dens classical 0,div_pos (by positivity) dens_zero_pos,kappa_ok.2,fun k => ?_⟩
  have e₁ : 2^110/dens classical 0*Q₀ ((k:ℝ)/2000) = 2^110*tl ((k:ℝ)/2000) := by
    change _*Geo.tail classical _ = _
    unfold tl
    ring
  have e₂ : 2^110/dens classical 0*dens classical ((k:ℝ)/2000) = 2^110*om ((k:ℝ)/2000) := by
    rw [dens_om ((k:ℝ)/2000)]
    field_simp [dens_zero_pos.ne']
    try ring
  rw [e₁,e₂]
  exact ⟨line_ok k,dens_ok k⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
end

/- Source module: E17SrcFast -/
@[expose] public section

/-! E.17, light route: the functions of E17SrcTail with natural numbers only, for the kernel. Subtraction
is cut off at 0, which keeps every lower bound true because the bounded quantity is positive. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {n r m : ℕ} {x : ℝ}

def upF (w Y : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.div (Nat.add (Nat.mul w (Nat.sub (Nat.add 80000000000000000 (Nat.mul Y Y)) (Nat.mul 400000000 Y)))
    79999999999999999) 80000000000000000) (Nat.div w 67108864)) 1
def dnF (w Y : ℕ) : ℕ :=
  Nat.sub (Nat.div (Nat.mul w (Nat.sub (Nat.add 48000000000000000000000000 (Nat.mul 600000000 (Nat.mul Y Y)))
    (Nat.add (Nat.mul 240000000000000000 Y) (Nat.mul Y (Nat.mul Y Y))))) 48000000000000000000000000)
    (Nat.add (Nat.div w 67108864) 1)
def turnF (n r : ℕ) : ℕ := Nat.mul r (Nat.add (Nat.mul 10 n) r)
def fhN (n r : ℕ) : ℕ := upF (wt n) (turnF n r)
def flN (n r : ℕ) : ℕ := dnF (wt n) (turnF n r)
def thG (d f r : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add d (Nat.div d 8388608)) 137217579779831) (Nat.div (Nat.mul r f) 2000)
def tlG (d f r : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.add d 137216400802480) (Nat.add (Nat.div d 8388608) 1)) (Nat.div (Nat.add (Nat.mul r f) 1999) 2000)
def gapF (n : ℕ) : ℕ := Nat.sub 8134473822189166639563769104686872 (jt n)
/-- Upper and lower bound of the tail at `m/2000`, `m ≤ 92805`; the density is read only between grid points. -/
def thF (m : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m 5) 0) (thG (gapF (Nat.div m 5)) 0 0) (thG (gapF (Nat.div m 5)) (flN (Nat.div m 5) (Nat.mod m 5)) (Nat.mod m 5))
def tlF (m : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m 5) 0) (tlG (gapF (Nat.div m 5)) 0 0) (tlG (gapF (Nat.div m 5)) (fhN (Nat.div m 5) 0) (Nat.mod m 5))

/-- Clamped positions. -/
def fhP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (fhN (Nat.div m 5) (Nat.mod m 5)) (fhN 18561 0)
def flP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (flN (Nat.div m 5) (Nat.mod m 5)) 0
def thP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (thF m) (thF 92805)
def tlP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (tlF m) 0

def fhi : ℤ → ℤ
  | .ofNat m => .ofNat (fhP m)
  | .negSucc m => .ofNat (fhP (Nat.succ m))
def flo : ℤ → ℤ
  | .ofNat m => .ofNat (flP m)
  | .negSucc m => .ofNat (flP (Nat.succ m))
def qhi : ℤ → ℤ
  | .ofNat m => .ofNat (thP m)
  | .negSucc m => .ofNat (Nat.sub 16268947644851398842291782391998185 (tlP (Nat.succ m)))
def qlo : ℤ → ℤ
  | .ofNat m => .ofNat (tlP m)
  | .negSucc m => .ofNat (Nat.sub 16268947644851398842265889446024042 (thP (Nat.succ m)))

/-! ### Comparison with the integer functions -/
theorem ndiv (a b : ℕ) : Nat.div a b = a/b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a%b := rfl
theorem turn_cast (n r : ℕ) : ((turnF n r:ℕ):ℤ) = turn n r := by
  unfold turnF turn
  simp only [Nat.mul_eq,Nat.add_eq]
  push_cast
  ring
theorem turn_le (h : n ≤ 18561) (h' : r ≤ 4) : turnF n r ≤ 928000 := by
  unfold turnF
  simp only [Nat.mul_eq,Nat.add_eq]
  have : r*(10*n+r) ≤ 4*(10*18561+4) := Nat.mul_le_mul h' (by omega)
  omega
theorem Wz_cast (n : ℕ) : Wz wt n = wt n := by simp [Wz]
theorem Jz_cast (n : ℕ) : Jz jt n = jt n := by simp [Jz]

theorem up_cast {w Y : ℕ} (h : Y ≤ 928000) : ((upF w Y:ℕ):ℤ) = fUpG Y w := by
  unfold upF fUpG cup
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
  have h₁ : 400000000*Y ≤ 80000000000000000+Y*Y := by omega
  have e : ((w*(80000000000000000+Y*Y-400000000*Y):ℕ):ℤ) = (w:ℤ)*(80000000000000000-400000000*(Y:ℤ)+(Y:ℤ)^2) := by
    rw [Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    ring
  rw [←e]
  generalize w*(80000000000000000+Y*Y-400000000*Y) = P
  omega
theorem dn_cast {w Y : ℕ} (h : Y ≤ 928000) : ((dnF w Y:ℕ):ℤ) = max 0 (fDnG Y w) := by
  unfold dnF fDnG
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
  have h₁ : 240000000000000000*Y+Y*(Y*Y) ≤ 48000000000000000000000000+600000000*(Y*Y) := by
    have h₂ : Y*(Y*Y) ≤ 928000*(Y*Y) := Nat.mul_le_mul_right _ h
    generalize Y*Y = Z at *
    generalize Y*Z = X at *
    omega
  have e : ((w*(48000000000000000000000000+600000000*(Y*Y)-(240000000000000000*Y+Y*(Y*Y))):ℕ):ℤ) =
      (w:ℤ)*(48000000000000000000000000-240000000000000000*(Y:ℤ)+600000000*(Y:ℤ)^2-(Y:ℤ)^3) := by
    rw [Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    ring
  rw [←e]
  generalize w*(48000000000000000000000000+600000000*(Y*Y)-(240000000000000000*Y+Y*(Y*Y))) = P
  omega

theorem fh_cast (h : n ≤ 18561) (h' : r ≤ 4) : ((fhN n r:ℕ):ℤ) = fUpN n r := by
  unfold fhN fUpN
  rw [up_cast (turn_le h h'),turn_cast,Wz_cast]
theorem fl_cast (h : n ≤ 18561) (h' : r ≤ 4) : ((flN n r:ℕ):ℤ) = max 0 (fDnN n r) := by
  unfold flN fDnN
  rw [dn_cast (turn_le h h'),turn_cast,Wz_cast]

theorem jt_le (h : n ≤ 18561) : (jt n:ℤ) ≤ jEnd := by
  obtain ⟨g₁,_⟩ := jz_ok table_ok (l:=n) (k:=18561) (by omega) (by omega) le_rfl
  rw [jEnd_eq,Jz_cast] at g₁
  have hi : 0 ≤ In (gz n) (gz 18561) := by
    refine in_nonneg ?_
    have : ((n:ℤ):ℝ) ≤ ((18561:ℤ):ℝ) := by exact_mod_cast h
    unfold gz
    exact div_le_div_of_nonneg_right this (by norm_num)
  have : (0:ℝ) ≤ ((jEnd-jt n:ℤ):ℝ) := le_trans (mul_nonneg (by norm_num) (by positivity)) g₁
  have : 0 ≤ jEnd-(jt n:ℤ) := by exact_mod_cast this
  omega
theorem gap_cast (h : n ≤ 18561) : ((gapF n:ℕ):ℤ) = jEnd-Jz jt n := by
  have h₁ := jt_le h
  rw [Jz_cast]
  unfold gapF
  simp only [Nat.sub_eq]
  unfold jEnd at *
  omega

/-- The two tail bounds at a table position. -/
theorem tail_fast (h : n ≤ 18561) (h' : r ≤ 4) :
    ((tlG (gapF n) (fhN n 0) r:ℕ):ℝ) ≤ 2^110*tl (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ∧
    2^110*tl (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ≤ (thG (gapF n) (flN n r) r:ℕ) := by
  obtain ⟨h₁,h₂⟩ := tail_ok (n:=n) (r:=r) (by omega) (by omega) (by omega) (by omega)
  have h₃ : 0 < 2^110*tl (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) := mul_pos (by positivity) (tl_pos _)
  have f₁ := fh_cast (n:=n) (r:=0) h (by omega)
  have f₂ := fl_cast h h'
  have g := gap_cast h
  have a₁ : ((r*fhN n 0:ℕ):ℤ) = (r:ℤ)*fUpN n 0 := by rw [Nat.cast_mul,f₁];rfl
  have b₁ : ((tlG (gapF n) (fhN n 0) r:ℕ):ℤ) = max 0 (tDnN n r) := by
    unfold tlG tDnN gm cup eLow
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
    rw [←g,←a₁]
    generalize r*fhN n 0 = P
    generalize gapF n = d
    omega
  constructor
  · have : ((tlG (gapF n) (fhN n 0) r:ℕ):ℝ) = max 0 (tDnN n r:ℝ) := by exact_mod_cast b₁
    rw [this]
    exact max_le h₃.le h₁
  rcases le_total 0 (fDnN n r) with k|k
  · refine h₂.trans ?_
    have a₂ : ((r*flN n r:ℕ):ℤ) = (r:ℤ)*fDnN n r := by rw [Nat.cast_mul,f₂,max_eq_right k]
    have : tUpN n r ≤ ((thG (gapF n) (flN n r) r:ℕ):ℤ) := by
      unfold thG tUpN gp eHigh
      simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
      rw [←g,←a₂]
      generalize r*flN n r = P
      generalize gapF n = d
      omega
    exact_mod_cast this
  obtain ⟨_,h₄⟩ := tail_ok (n:=n) (r:=0) (by omega) (by omega) le_rfl (by omega)
  have a₂ : flN n r = 0 := by
    rw [max_eq_left k] at f₂
    exact_mod_cast f₂
  have : tUpN n 0 ≤ ((thG (gapF n) (flN n r) r:ℕ):ℤ) := by
    rw [a₂]
    unfold thG tUpN gp eHigh
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
    rw [←g]
    generalize gapF n = d
    omega
  refine (mul_le_mul_of_nonneg_left (tl_anti ?_) (by positivity)).trans (h₄.trans (by exact_mod_cast this))
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast (by omega : 5*(n:ℤ)+0 ≤ 5*(n:ℤ)+(r:ℤ))

theorem edge_fast (h : n ≤ 18561) :
    ((tlG (gapF n) 0 0:ℕ):ℝ) ≤ 2^110*tl (((5*(n:ℤ)+((0:ℕ):ℤ):ℤ):ℝ)/2000) ∧
    2^110*tl (((5*(n:ℤ)+((0:ℕ):ℤ):ℤ):ℝ)/2000) ≤ (thG (gapF n) 0 0:ℕ) := by
  have h₁ := tail_fast (n:=n) (r:=0) h (by omega)
  have e₁ (f : ℕ) : tlG (gapF n) f 0 = tlG (gapF n) 0 0 := by
    unfold tlG;simp only [Nat.mul_eq,Nat.zero_mul]
  have e₂ (f : ℕ) : thG (gapF n) f 0 = thG (gapF n) 0 0 := by
    unfold thG;simp only [Nat.mul_eq,Nat.zero_mul]
  rwa [e₁,e₂] at h₁

theorem cond_in (h : m ≤ 92805) (a b : ℕ) : cond (Nat.ble m 92805) a b = a := by
  rw [Nat.ble_eq_true_of_le h,cond_true]
theorem cond_out (h : 92805 < m) (a b : ℕ) : cond (Nat.ble m 92805) a b = b := by
  have k : Nat.ble m 92805 = false := by
    rw [←Bool.not_eq_true,Nat.ble_eq]
    exact not_le.mpr h
  rw [k,cond_false]
theorem cond_zero (h : m = 0) (a b : ℕ) : cond (Nat.beq m 0) a b = a := by rw [h];rfl
theorem cond_some (h : m ≠ 0) (a b : ℕ) : cond (Nat.beq m 0) a b = b := by
  have k : Nat.beq m 0 = false := by
    rw [←Bool.not_eq_true]
    exact fun g => h (Nat.eq_of_beq_eq_true g)
  rw [k,cond_false]

theorem spot_fast (h : m ≤ 92805) :
    ((tlF m:ℕ):ℝ) ≤ 2^110*tl (((m:ℤ):ℝ)/2000) ∧ 2^110*tl (((m:ℤ):ℝ)/2000) ≤ (thF m:ℕ) := by
  unfold tlF thF
  rw [ndiv,nmod]
  by_cases k : m%5 = 0
  · have h₁ := edge_fast (n:=m/5) (by omega)
    have e : 5*((m/5:ℕ):ℤ)+((0:ℕ):ℤ) = m := by omega
    rw [e] at h₁
    rw [cond_zero k,cond_zero k]
    exact h₁
  have h₁ := tail_fast (n:=m/5) (r:=m%5) (by omega) (by omega)
  have e : 5*((m/5:ℕ):ℤ)+((m%5:ℕ):ℤ) = m := by omega
  rw [e] at h₁
  rw [cond_some k,cond_some k]
  exact h₁

theorem half_fast (m : ℕ) :
    ((tlP m:ℕ):ℝ) ≤ 2^110*tl (((m:ℤ):ℝ)/2000) ∧ 2^110*tl (((m:ℤ):ℝ)/2000) ≤ (thP m:ℕ) := by
  unfold tlP thP
  rcases le_or_gt m 92805 with h|h
  · rw [cond_in h,cond_in h]
    exact spot_fast h
  rw [cond_out h,cond_out h]
  have ho := tl_pos (((m:ℤ):ℝ)/2000)
  refine ⟨by rw [Nat.cast_zero];positivity,le_trans (mul_le_mul_of_nonneg_left (tl_anti ?_)
    (by positivity)) (spot_fast (m:=92805) le_rfl).2⟩
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast h.le

theorem side_fast (m : ℕ) :
    ((flP m:ℕ):ℝ) ≤ 2^110*om (((m:ℤ):ℝ)/2000) ∧ 2^110*om (((m:ℤ):ℝ)/2000) ≤ (fhP m:ℕ) := by
  have ho := om_pos (((m:ℤ):ℝ)/2000)
  have key (n r : ℕ) (h : n ≤ 18561) (h' : r ≤ 4) :
      ((flN n r:ℕ):ℝ) ≤ 2^110*om (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ∧
      2^110*om (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ≤ (fhN n r:ℕ) := by
    obtain ⟨h₁,h₂⟩ := node_ok (n:=n) (r:=r) (by omega) (by omega) (by omega) (by omega)
    have e₁ : ((flN n r:ℕ):ℝ) = max 0 (fDnN n r:ℝ) := by exact_mod_cast fl_cast h h'
    have e₂ : ((fhN n r:ℕ):ℝ) = fUpN n r := by exact_mod_cast fh_cast h h'
    rw [e₁,e₂]
    exact ⟨max_le (mul_pos (by positivity) (om_pos _)).le h₁,h₂⟩
  unfold flP fhP
  rcases le_or_gt m 92805 with h|h
  · rw [cond_in h,cond_in h,ndiv,nmod]
    have h₁ := key (m/5) (m%5) (by omega) (by omega)
    have e : 5*((m/5:ℕ):ℤ)+((m%5:ℕ):ℤ) = m := by omega
    rw [e] at h₁
    exact h₁
  rw [cond_out h,cond_out h]
  refine ⟨by rw [Nat.cast_zero];positivity,le_trans (mul_le_mul_of_nonneg_left (om_anti ?_ ?_)
    (by positivity)) (key 18561 0 le_rfl (by omega)).2⟩
  · norm_num
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast h.le

theorem flip_pos (m : ℕ) : ((Int.negSucc m:ℤ):ℝ)/2000 = -((((Nat.succ m:ℕ):ℤ):ℝ)/2000) := by
  rw [Int.negSucc_eq]
  push_cast
  ring

/-- The survival function and the density of the source in the common scale `κ`, for the kernel. -/
theorem src_fast : ∃ κ : ℝ, 0 < κ ∧ κ ≤ qTot ∧ ∀ k : ℤ,
    ((qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ qhi k) ∧
    ((flo k:ℝ) ≤ κ*dens classical ((k:ℝ)/2000) ∧ κ*dens classical ((k:ℝ)/2000) ≤ fhi k) := by
  refine ⟨2^110/dens classical 0,div_pos (by positivity) dens_zero_pos,kappa_ok.2,fun k => ?_⟩
  have e₁ : 2^110/dens classical 0*Q₀ ((k:ℝ)/2000) = 2^110*tl ((k:ℝ)/2000) := by
    change _*Geo.tail classical _ = _
    unfold tl
    ring
  have e₂ : 2^110/dens classical 0*dens classical ((k:ℝ)/2000) = 2^110*om ((k:ℝ)/2000) := by
    rw [dens_om ((k:ℝ)/2000)]
    field_simp [dens_zero_pos.ne']
    try ring
  rw [e₁,e₂]
  cases k with
  | ofNat m =>
    have h₁ := half_fast m
    have h₂ := side_fast m
    exact ⟨h₁,h₂⟩
  | negSucc m =>
    obtain ⟨h₁,h₂⟩ := half_fast (Nat.succ m)
    have h₃ := side_fast (Nat.succ m)
    obtain ⟨h₄,h₅⟩ := half_ok
    have p := tl_pos (((Int.negSucc m:ℤ):ℝ)/2000)
    rw [flip_pos] at p ⊢
    rw [om_neg]
    refine ⟨?_,h₃⟩
    rw [tl_neg] at p ⊢
    have p' := mul_pos (by positivity : (0:ℝ) < 2^110) p
    have q₁ : ((qlo (Int.negSucc m):ℤ):ℝ) = max 0 ((halfLo:ℝ)-(thP (Nat.succ m):ℕ)) := by
      have : qlo (Int.negSucc m) = max 0 (halfLo-(thP (Nat.succ m):ℕ)) := by
        change ((16268947644851398842265889446024042-thP (Nat.succ m):ℕ):ℤ) = _
        unfold halfLo
        generalize thP (Nat.succ m) = P
        omega
      rw [this]
      push_cast
      rfl
    have q₂ : (halfHi:ℝ)-(tlP (Nat.succ m):ℕ) ≤ ((qhi (Int.negSucc m):ℤ):ℝ) := by
      have : halfHi-(tlP (Nat.succ m):ℕ) ≤ qhi (Int.negSucc m) := by
        change _ ≤ ((16268947644851398842291782391998185-tlP (Nat.succ m):ℕ):ℤ)
        unfold halfHi
        generalize tlP (Nat.succ m) = P
        omega
      exact_mod_cast this
    constructor
    · rw [q₁]
      exact max_le p'.le (by linarith only [h₂,h₄])
    linarith only [h₁,h₅,q₂]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
end

/- Source module: E17SrcDT -/
@[expose] public section

/-! E.17, light route: the table of E17SrcFast in the form of E17LightDens (`DT.OK`) and of `Tabs.OK.q`. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound

def srcDT : DT := ⟨flo,fhi,qTot⟩

theorem srcDT_ok {t : Tabs} (h₁ : t.qlo = qlo) (h₂ : t.qhi = qhi) : DT.OK t srcDT := by
  constructor
  rw [h₁,h₂]
  exact src_fast
theorem src_q {t : Tabs} (h₁ : t.qlo = qlo) (h₂ : t.qhi = qhi) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℤ, (t.qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ t.qhi k := by
  obtain ⟨κ,h,_,hk⟩ := src_fast
  rw [h₁,h₂]
  exact ⟨κ,h,fun k => (hk k).1⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
end
