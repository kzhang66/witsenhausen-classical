/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRelabel





/- Source module: PracCutFast -/
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Wits.Gaussian.Local.Cutoff.Fold
open Wits.Gaussian.Local.Cutoff Wits.Gaussian.Local Low Sites Charge Numbers Table BW Finset
noncomputable section
def hN (a : ℕ) : ℕ := (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (nat_lit 2000000000000000000000000) a) (nat_lit 23592959999)) (nat_lit 23592960000))) a) (nat_lit 22282239999)) (nat_lit 22282240000))) a) (nat_lit 20971519999)) (nat_lit 20971520000))) a) (nat_lit 19660799999)) (nat_lit 19660800000))) a) (nat_lit 18350079999)) (nat_lit 18350080000))) a) (nat_lit 17039359999)) (nat_lit 17039360000))) a) (nat_lit 15728639999)) (nat_lit 15728640000))) a) (nat_lit 14417919999)) (nat_lit 14417920000))) a) (nat_lit 13107199999)) (nat_lit 13107200000))) a) (nat_lit 11796479999)) (nat_lit 11796480000))) a) (nat_lit 10485759999)) (nat_lit 10485760000))) a) (nat_lit 9175039999)) (nat_lit 9175040000))) a) (nat_lit 7864319999)) (nat_lit 7864320000))) a) (nat_lit 6553599999)) (nat_lit 6553600000))) a) (nat_lit 5242879999)) (nat_lit 5242880000))) a) (nat_lit 3932159999)) (nat_lit 3932160000))) a) (nat_lit 2621439999)) (nat_lit 2621440000))) a) (nat_lit 1310719999)) (nat_lit 1310720000)))
def pN (x0 : ℕ) : ℕ := force (Nat.div (Nat.add (Nat.mul x0 x0) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000)) fun x1 => force (Nat.div (Nat.add (Nat.mul x1 x1) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000)) fun x2 => force (Nat.div (Nat.add (Nat.mul x2 x2) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000)) fun x3 => force (Nat.div (Nat.add (Nat.mul x3 x3) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000)) fun x4 => force (Nat.div (Nat.add (Nat.mul x4 x4) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000)) fun x5 => force (Nat.div (Nat.add (Nat.mul x5 x5) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000)) fun x6 => x6
/-- `node s 128 d`, with `q = s^2` -/
def nN (q d : ℕ) : ℕ := force (Nat.mul q (Nat.mul d d)) fun a => force (hN a) pN
/-- `level` from two neighbouring nodes -/
def lv (x y : ℕ) : ℕ := Nat.div (Nat.add (Nat.add x y) 1) 2
def stp (q m x y z acc : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
    force (nN q (Nat.succ m)) fun x' => force (nN q (Nat.add 129 m)) fun y' => force (nN q (Nat.sub 127 m)) fun z' => force (lv x x') fun l =>
    force (Nat.add acc (Nat.add (Nat.div (nat_lit 1000000000000000000000000000000000000000000000000) (Nat.add l (lv y y'))) (Nat.div (nat_lit 1000000000000000000000000000000000000000000000000) (Nat.add l (lv z' z))))) fun acc => ih (Nat.succ m) x' y' z' acc
def go (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ acc => acc) (fun _ ih m x y z acc => stp q m x y z acc ih)
theorem go_stp (q k m x y z acc : ℕ) : go q (k+1) m x y z acc = stp q m x y z acc (go q k) := rfl
def test (c s : ℕ) : Bool :=
  force (Nat.mul s s) fun q => force (nN q 128) fun y => Nat.ble (Nat.mul c (nat_lit 200000000000000000000000000000000000000000000)) (Nat.mul (Nat.mul (nat_lit 7978845608028600) (Nat.mul q s)) (go q 64 0 (nN q 0) y y 0))
theorem fe {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl
theorem up_c (x : ℕ) {c c1 : ℕ} (h : c1+1 = c) : up x c = Nat.div (Nat.add x c1) c := by subst h; rfl
theorem hstep (a j : ℕ) {c c1 : ℕ} (h : 1310720000*(18-j) = c) (h' : c1+1 = c) :
    horner a 1310720000 (j+1) = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 j) a) c1) c) := by
  rw [← up_c _ h',← h]
  show unit+_ = _
  rw [show unit = nat_lit 1000000000000000000000000 by decide +kernel]; rfl
theorem hs0 (a : ℕ) : horner a 1310720000 1 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 0) a) (nat_lit 23592959999)) (nat_lit 23592960000)) := hstep a 0 (by decide +kernel) (by decide +kernel)
theorem hs1 (a : ℕ) : horner a 1310720000 2 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 1) a) (nat_lit 22282239999)) (nat_lit 22282240000)) := hstep a 1 (by decide +kernel) (by decide +kernel)
theorem hs2 (a : ℕ) : horner a 1310720000 3 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 2) a) (nat_lit 20971519999)) (nat_lit 20971520000)) := hstep a 2 (by decide +kernel) (by decide +kernel)
theorem hs3 (a : ℕ) : horner a 1310720000 4 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 3) a) (nat_lit 19660799999)) (nat_lit 19660800000)) := hstep a 3 (by decide +kernel) (by decide +kernel)
theorem hs4 (a : ℕ) : horner a 1310720000 5 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 4) a) (nat_lit 18350079999)) (nat_lit 18350080000)) := hstep a 4 (by decide +kernel) (by decide +kernel)
theorem hs5 (a : ℕ) : horner a 1310720000 6 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 5) a) (nat_lit 17039359999)) (nat_lit 17039360000)) := hstep a 5 (by decide +kernel) (by decide +kernel)
theorem hs6 (a : ℕ) : horner a 1310720000 7 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 6) a) (nat_lit 15728639999)) (nat_lit 15728640000)) := hstep a 6 (by decide +kernel) (by decide +kernel)
theorem hs7 (a : ℕ) : horner a 1310720000 8 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 7) a) (nat_lit 14417919999)) (nat_lit 14417920000)) := hstep a 7 (by decide +kernel) (by decide +kernel)
theorem hs8 (a : ℕ) : horner a 1310720000 9 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 8) a) (nat_lit 13107199999)) (nat_lit 13107200000)) := hstep a 8 (by decide +kernel) (by decide +kernel)
theorem hs9 (a : ℕ) : horner a 1310720000 10 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 9) a) (nat_lit 11796479999)) (nat_lit 11796480000)) := hstep a 9 (by decide +kernel) (by decide +kernel)
theorem hs10 (a : ℕ) : horner a 1310720000 11 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 10) a) (nat_lit 10485759999)) (nat_lit 10485760000)) := hstep a 10 (by decide +kernel) (by decide +kernel)
theorem hs11 (a : ℕ) : horner a 1310720000 12 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 11) a) (nat_lit 9175039999)) (nat_lit 9175040000)) := hstep a 11 (by decide +kernel) (by decide +kernel)
theorem hs12 (a : ℕ) : horner a 1310720000 13 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 12) a) (nat_lit 7864319999)) (nat_lit 7864320000)) := hstep a 12 (by decide +kernel) (by decide +kernel)
theorem hs13 (a : ℕ) : horner a 1310720000 14 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 13) a) (nat_lit 6553599999)) (nat_lit 6553600000)) := hstep a 13 (by decide +kernel) (by decide +kernel)
theorem hs14 (a : ℕ) : horner a 1310720000 15 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 14) a) (nat_lit 5242879999)) (nat_lit 5242880000)) := hstep a 14 (by decide +kernel) (by decide +kernel)
theorem hs15 (a : ℕ) : horner a 1310720000 16 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 15) a) (nat_lit 3932159999)) (nat_lit 3932160000)) := hstep a 15 (by decide +kernel) (by decide +kernel)
theorem hs16 (a : ℕ) : horner a 1310720000 17 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 16) a) (nat_lit 2621439999)) (nat_lit 2621440000)) := hstep a 16 (by decide +kernel) (by decide +kernel)
theorem hs17 (a : ℕ) : horner a 1310720000 18 = Nat.add (nat_lit 1000000000000000000000000) (Nat.div (Nat.add (Nat.mul (horner a 1310720000 17) a) (nat_lit 1310719999)) (nat_lit 1310720000)) := hstep a 17 (by decide +kernel) (by decide +kernel)
theorem hN_eq (a : ℕ) : horner a 1310720000 18 = hN a := by
  unfold hN
  rw [hs17,hs16,hs15,hs14,hs13,hs12,hs11,hs10,hs9,hs8,hs7,hs6,hs5,hs4,hs3,hs2,hs1,hs0,show horner a 1310720000 0 = nat_lit 2000000000000000000000000 from (by decide +kernel : 2*unit = nat_lit 2000000000000000000000000)]
theorem pstep (n j : ℕ) : power n (j+1) = Nat.div (Nat.add (Nat.mul (power n j) (power n j)) (nat_lit 999999999999999999999999)) (nat_lit 1000000000000000000000000) := by
  show up _ unit = _
  rw [show unit = nat_lit 1000000000000000000000000 by decide +kernel]; exact up_c _ (by decide +kernel)
theorem pN_eq (n : ℕ) : power n 6 = pN n := by
  unfold pN
  rw [fe,fe,fe,fe,fe,fe,pstep,pstep,pstep,pstep,pstep,pstep]; rfl
theorem nN_eq (s d : ℕ) : nN (Nat.mul s s) d = node s 128 d := by
  unfold nN node expUpper
  rw [fe,fe,← pN_eq,← hN_eq,show Nat.mul (Nat.mul s s) (Nat.mul d d) = s*s*d*d from (Nat.mul_assoc _ _ _).symm]
/-- `level` at distance `d` -/
def lvl (s d : ℕ) : ℕ := lv (node s 128 d) (node s 128 (d+1))
theorem lv_eq (x y : ℕ) : up (x+y) 2 = lv x y := up_c _ rfl
theorem lv_comm (x y : ℕ) : lv x y = lv y x := by unfold lv; rw [show Nat.add x y = Nat.add y x from Nat.add_comm _ _]
theorem lev_hi (s d : ℕ) : level s (64+d) = lvl s d := by
  unfold level tap lvl; rw [show distAt (64+d) = d by unfold distAt; omega,show distAt (64+d+1) = d+1 by unfold distAt; omega,lv_eq]
theorem lev_lo (s d : ℕ) (h : d < 64) : level s (63-d) = lvl s d := by
  unfold level tap lvl; rw [show distAt (63-d) = d+1 by unfold distAt; omega,show distAt (63-d+1) = d by unfold distAt; omega,lv_eq,lv_comm]
def cl (a b : ℕ) : ℕ := Nat.div (nat_lit 1000000000000000000000000000000000000000000000000) (Nat.add a b)
theorem cell_eq (a b : ℕ) : cell a b 1 1 unit = cl a b := by
  unfold cell cl
  rw [show unit*unit*(1*1) = nat_lit 1000000000000000000000000000000000000000000000000 by decide +kernel,show a*(1*1)+1*1*b = Nat.add a b by rw [Nat.mul_one,Nat.mul_one,Nat.one_mul]; rfl]; rfl
theorem cl_comm (a b : ℕ) : cl a b = cl b a := by unfold cl; rw [show Nat.add a b = Nat.add b a from Nat.add_comm _ _]
theorem pre_sum (s n : ℕ) : prefixSum s n = ∑ i ∈ range n, slice s i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ,← ih]; rfl
theorem split4 (f : ℕ → ℕ) : ∑ i ∈ range 256, f i = ∑ m ∈ range 64, ((f (63-m)+f (64+m))+(f (191-m)+f (192+m))) := by
  have r (g : ℕ → ℕ) : ∑ m ∈ range 64, g (63-m) = ∑ m ∈ range 64, g m := by
    have := sum_range_reflect g 64
    rw [← this]
  have r₂ : ∑ m ∈ range 64, f (191-m) = ∑ m ∈ range 64, f (128+m) := by
    rw [← r (fun m => f (128+m))]
    refine sum_congr rfl fun m hm => ?_
    have := mem_range.mp hm
    show f (191-m) = f (128+(63-m)); congr 1; omega
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,r f,r₂,show (256:ℕ) = 64+(64+(64+64)) from rfl,sum_range_add,sum_range_add,sum_range_add]
  simp only [← Nat.add_assoc]
def tm (s m : ℕ) : ℕ := Nat.add (cl (lvl s m) (lvl s (128+m))) (cl (lvl s m) (lvl s (127-m)))
theorem pre_eq (s : ℕ) : prefixSum s 256 = 2*∑ m ∈ range 64, tm s m := by
  rw [pre_sum,split4,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.mp hm
  unfold slice
  rw [cell_eq,cell_eq,cell_eq,cell_eq,lev_lo s m hm,lev_hi s m,show 255-(63-m) = 64+(128+m) by omega,show 255-(64+m) = 64+(127-m) by omega,show 191-m = 64+(127-m) by omega,
    show 255-(64+(127-m)) = 64+m by omega,show 192+m = 64+(128+m) by omega,show 255-(64+(128+m)) = 63-m by omega,lev_lo s m hm,lev_hi s m,lev_hi,lev_hi,
    cl_comm (lvl s (127-m)),cl_comm (lvl s (128+m))]
  unfold tm
  show _ = 2*(cl _ _+cl _ _); omega
theorem go_succ (s k m x y z acc : ℕ) : go (Nat.mul s s) (k+1) m x y z acc = go (Nat.mul s s) k (m+1) (node s 128 (m+1)) (node s 128 (Nat.add 129 m)) (node s 128 (Nat.sub 127 m))
    (Nat.add acc (Nat.add (cl (lv x (node s 128 (m+1))) (lv y (node s 128 (Nat.add 129 m)))) (cl (lv x (node s 128 (m+1))) (lv (node s 128 (Nat.sub 127 m)) z)))) := by
  rw [go_stp]; unfold stp
  rw [fe,fe,fe,fe,fe,nN_eq,nN_eq,nN_eq]; rfl
theorem go_eq (s : ℕ) : ∀ k m acc, m+k ≤ 64 → go (Nat.mul s s) k m (node s 128 m) (node s 128 (128+m)) (node s 128 (128-m)) acc = acc+∑ i ∈ range k, tm s (m+i) := by
  intro k
  induction k with
  | zero => intro m acc _; rfl
  | succ k ih =>
    intro m acc h
    rw [go_succ]
    have := ih (m+1) (acc+tm s m) (by omega)
    rw [sum_range_succ',← Nat.add_assoc,Nat.add_right_comm]
    rw [show ∑ i ∈ range k, tm s (m+(i+1)) = ∑ i ∈ range k, tm s (m+1+i) from sum_congr rfl fun i _ => by congr 1; omega]
    refine Eq.trans ?_ this
    rw [show 128+(m+1) = Nat.add 129 m by simp only [Nat.add_eq]; omega,show 128-(m+1) = Nat.sub 127 m by simp only [Nat.sub_eq]; omega]
    unfold tm lvl
    rw [show 128+m+1 = Nat.add 129 m by simp only [Nat.add_eq]; omega,show 127-m+1 = 128-m by omega]
    rfl
theorem ok {c s : ℕ} (h : test c s = true) : c ≤ cents s := by
  unfold test at h
  rw [fe,fe,nN_eq,nN_eq] at h
  have g := go_eq s 64 0 0 (by omega)
  rw [show 128+0 = 128 from rfl,show 128-0 = 128 from rfl] at g
  rw [g] at h
  have h := Nat.le_of_ble_eq_true h
  unfold cents
  rw [Nat.le_div_iff_mul_le (by decide +kernel),pre_eq]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h (Nat.le_of_eq ?_))
  · rw [show 128*10^14*25^3*unit = 200000000000000000000000000000000000000000000 by decide +kernel]; rfl
  · rw [show phiInt = 39894228040143 from rfl]
    simp only [Nat.mul_eq,Nat.zero_add]; ring
end
end Wits.Gaussian.Local.Cutoff.Fold
end

/- Source module: PracCut0104_M -/
@[expose] public section

/-! ### PracCut0104 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof104 : 47 ≤ cents 105 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0105 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof105 : 46 ≤ cents 106 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0106 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof106 : 44 ≤ cents 107 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0107 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof107 : 43 ≤ cents 108 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0108 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof108 : 42 ≤ cents 109 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0109 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof109 : 40 ≤ cents 110 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0110 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof110 : 39 ≤ cents 111 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0111 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof111 : 38 ≤ cents 112 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0112 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof112 : 36 ≤ cents 113 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0113 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof113 : 35 ≤ cents 114 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0114 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof114 : 34 ≤ cents 115 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0115 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof115 : 33 ≤ cents 116 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0116 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof116 : 32 ≤ cents 117 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCutCell -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
variable {s i : ℕ}

theorem level_bound (hs : s ≤ 117) (hi : i < 256) :
    av (gap s) 1 (knot i) (knot (i+1)) ≤ amount (level s i) := by
  have hh := add_le_add (taps hs hi.le) (taps hs hi)
  rw [av,mul_one]
  apply le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2))
  rw [level,amount,amount,amount]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (up_r (tap s i+tap s (i+1)) (show 0 < 2 by decide)) unit_r.le)
  rw [Nat.cast_ofNat,Nat.cast_add];ring

theorem opposite (hi : i < 256) (k : ℝ) :
    av k 1 (knot (255-i)) (knot (255-i+1)) =
      av k 1 (1-knot i) (1-knot (i+1)) := by
  have h : i ≤ 255 := by omega
  have h1 : knot (255-i)=1-knot (i+1) := by
    unfold knot;rw [Nat.cast_sub h];push_cast;ring
  have h2 : knot (255-i+1)=1-knot i := by
    unfold knot;rw [Nat.cast_add,Nat.cast_sub h];push_cast;ring
  rw [h1,h2,av,av,add_comm]

theorem single (hs : s ≤ 117) (hi : i < 256) :
    1/128*rho*gap s^3*amount (slice s i) ≤
      ∫ t in knot i..knot (i+1), Charge.core (gap s) t 1 1 := by
  have h1 := level_bound hs (show 255-i < 256 by omega)
  rw [opposite hi] at h1
  have hd : knot (i+1)-knot i=1/128 := by unfold knot;push_cast;ring
  have hh : knot i < knot (i+1) := by linarith
  have hq : 0 ≤ gap s := by unfold gap;positivity
  have hu : amount unit ≤ 1 := by rw [amount,div_self unit_r.ne']
  have hk := term_safe one_pos one_pos (by decide : 0 < (1:ℕ)) (by decide : 0 < (1:ℕ))
    hq hh.le unit hu (level_bound hs hi) h1
  simp only [hd,Nat.cast_one,div_one,one_pow,mul_one,one_mul] at hk
  exact hk.trans (trapezoid one_pos one_pos hq hh)

end Wits.Gaussian.Local.Cutoff
end
end
end

/- Source module: PracCut088_M -/
@[expose] public section

/-! ### PracCut088 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof88 : 71 ≤ cents 89 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut089 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof89 : 69 ≤ cents 90 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut090 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof90 : 68 ≤ cents 91 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut091 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof91 : 66 ≤ cents 92 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut092 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof92 : 65 ≤ cents 93 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut093 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof93 : 63 ≤ cents 94 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut094 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof94 : 62 ≤ cents 95 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut095 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof95 : 60 ≤ cents 96 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut096 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof96 : 59 ≤ cents 97 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut097 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof97 : 57 ≤ cents 98 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut098 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof98 : 56 ≤ cents 99 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut099 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof99 : 54 ≤ cents 100 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0100 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof100 : 53 ≤ cents 101 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0101 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof101 : 51 ≤ cents 102 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0102 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof102 : 50 ≤ cents 103 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCut0103 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem proof103 : 49 ≤ cents 104 := Fold.ok (by decide +kernel)

end Wits.Gaussian.Local.Cutoff
end
end
end
