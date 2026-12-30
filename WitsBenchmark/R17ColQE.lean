module
import WitsBenchmark.V14Names
public import WitsBenchmark.R17ColQ
@[expose] public section

/-! E.17, force columns: the interpolated sums of a target against the exact sums. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Real (exp)
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option exponentiation.threshold 5000

/-! ### Digits of the packed numbers -/
theorem pkf_lin {ι : Type*} (J : Finset ι) (b n : ℕ) (f : ι → ℕ → ℕ) (u : ι → ℕ) :
    ∑ j ∈ J, pkf b n (f j)*u j = pkf b n (fun i => ∑ j ∈ J, f j i*u j) := by
  have := pkf_sum J b n f (fun _ _ => 0) u (fun _ => 0)
  simpa using this
theorem pkf_join (b n k : ℕ) (f g : ℕ → ℕ) : pkf b n f+pkf b k g*2^(b*n) = pkf b (n+k) (fun i => if i < n then f i else g (i-n)) := by
  unfold pkf
  rw [Finset.sum_range_add,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by beta_reduce;rw [ite_eq_left (Finset.mem_range.mp hi)]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,mul_assoc,←pow_add,mul_add,add_comm (b*i)]
/-- A number is the packed number of its digits. -/
theorem pkf_dig (b : ℕ) : ∀ (n A : ℕ), A < 2^(b*n) → pkf b n (dig b A) = A
  | 0,A,h => by
    rw [mul_zero,pow_zero] at h
    unfold pkf
    rw [Finset.sum_range_zero];omega
  | n+1,A,h => by
    have hp : 0 < 2^b := by positivity
    rw [pkf_succ]
    have e : (fun i => dig b A (i+1)) = dig b (A/2^b) := by
      funext i
      unfold dig
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,mul_add,mul_one,add_comm (b*i)]
    rw [e,pkf_dig b n (A/2^b) (by rw [Nat.div_lt_iff_lt_mul hp,←pow_add];rwa [mul_add,mul_one] at h)]
    unfold dig
    rw [Nat.and_two_pow_sub_one_eq_mod,mul_zero,Nat.shiftRight_zero]
    exact Nat.mod_add_div' A (2^b)

theorem hQ_le (e p q : ℕ) : hQ e p q ≤ q := by
  unfold hQ
  refine Nat.div_le_of_le_mul ?_
  have : e*(p*q) = e*p*q := by ring
  rw [this,Nat.add_mul]
  exact Nat.le_add_right _ _
theorem hQ_real {E X p q : ℕ} (hE : 0 < E) (hX : 0 < X) (hp : 0 < p) (hq : 0 < q) :
    |(hQ (E*X) p q:ℝ)-q*((X:ℝ)/(X+(q:ℝ)*2^256/(p*E)))| ≤ 1 := by
  have a₁ : (0:ℝ) < E := by exact_mod_cast hE
  have a₂ : (0:ℝ) < X := by exact_mod_cast hX
  have a₃ : (0:ℝ) < p := by exact_mod_cast hp
  have a₄ : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < E*X*p+q*2^256 := by positivity
  have h := fl_ok (((E*X*(p*q):ℕ):ℤ)) (((E*X*p+q*2^256:ℕ):ℤ)) (by exact_mod_cast hd.ne')
  have e : Int.ediv ((E*X*(p*q):ℕ):ℤ) ((E*X*p+q*2^256:ℕ):ℤ) = ((hQ (E*X) p q:ℕ):ℤ) := rfl
  rw [e] at h
  have e2 : (q:ℝ)*((X:ℝ)/(X+(q:ℝ)*2^256/(p*E))) = (E:ℝ)*X*(p*q)/(E*X*p+q*2^256) := by field_simp
  rw [e2,abs_sub_comm]
  push_cast at h
  norm_num at h ⊢
  exact h

section
variable {R : ℕ} {G lo : ℤ} {m : ℕ}
/-- Atoms of the ordinate `lo+c`. -/
def pA (lo : ℤ) (c : ℕ) : ℕ := gau (20*(lo+(c:ℕ)).natAbs)
def qA (G lo : ℤ) (c : ℕ) : ℕ := gau (ordS G (lo+(c:ℕ))).natAbs
theorem digQ (hm : m ≤ 1151) (hr : ∀ i < m, ∀ x, InRange (slotZS R G (lo+(i:ℕ)) x)) (hq : ∀ i < m, gau (ordS G (lo+(i:ℕ))).natAbs ≤ 2^129)
    (e : ℕ) {j : ℕ} (hj : j < 14) :
    digF (totQ e (cellsOf R G m lo .nil)) (14+j) = ∑ c ∈ Finset.range m, slotZS R G (lo+(c:ℕ)) true j*hQ e (pA lo c) (qA G lo c) ∧
    digF (totQ e (cellsOf R G m lo .nil)) j = ∑ c ∈ Finset.range m, slotZS R G (lo+(c:ℕ)) false j*hQ e (pA lo c) (qA G lo c) := by
  have t : totQ e (cellsOf R G m lo .nil) = pkf 288 28 (fun i => ∑ c ∈ Finset.range m,
      (if i < 14 then slotZS R G (lo+(c:ℕ)) false i else slotZS R G (lo+(c:ℕ)) true (i-14))*hQ e (pA lo c) (qA G lo c)) := by
    rw [totQ_cells,totQ,zero_add,←pkf_lin (Finset.range m) 288 28 (fun c i => if i < 14 then slotZS R G (lo+(c:ℕ)) false i else slotZS R G (lo+(c:ℕ)) true (i-14))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := pkf_join 288 14 14 (slotZS R G (lo+(c:ℕ)) false) (slotZS R G (lo+(c:ℕ)) true)
    rw [add_comm (pkf 288 14 (slotZS R G (lo+(c:ℕ)) true)*2^4032)]
    exact congrArg (·*_) this
  have b : ∀ i < 28, (∑ c ∈ Finset.range m,
      (if i < 14 then slotZS R G (lo+(c:ℕ)) false i else slotZS R G (lo+(c:ℕ)) true (i-14))*hQ e (pA lo c) (qA G lo c)) < 2^288 := by
    intro i hi
    have h : (∑ c ∈ Finset.range m, (if i < 14 then slotZS R G (lo+(c:ℕ)) false i else slotZS R G (lo+(c:ℕ)) true (i-14))*hQ e (pA lo c) (qA G lo c)) ≤
        ∑ c ∈ Finset.range m, TOP*2^129 := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hc := Finset.mem_range.mp hc
      refine Nat.mul_le_mul ?_ ((hQ_le _ _ _).trans (hq c hc))
      split_ifs with q
      · exact (hr c hc false i q).2
      exact (hr c hc true (i-14) (by omega)).2
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
    refine lt_of_le_of_lt (h.trans (Nat.mul_le_mul_right _ hm)) ?_
    unfold TOP
    norm_num
  constructor
  · rw [digF_eq,t,dig_pkf 288 28 _ b (14+j) (by omega)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
  rw [digF_eq,t,dig_pkf 288 28 _ b j (by omega)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ite_eq_left hj]
end

/-- Fields of a combination. -/
theorem field_comb {D : Dz} {K dl : ℕ} (hD : DesOK D K dl) (u v : ℕ → ℕ) (hu : ∀ l, u l < 2^290) (hv : ∀ l, v l < 2^290) {i : ℕ} (hi : i ≤ K) :
    fd (∑ l ∈ Finset.range D.len, (u l*D.A l+v l*D.B l)) i = ∑ l ∈ Finset.range D.len, (u l*fd (D.A l) i+v l*fd (D.B l) i) := by
  have e : ∑ l ∈ Finset.range D.len, (u l*D.A l+v l*D.B l) = pkf 384 (K+1) (fun i => ∑ l ∈ Finset.range D.len, (dig 384 (D.A l) i*u l+dig 384 (D.B l) i*v l)) := by
    rw [←pkf_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨a,b⟩ := hD.bigA l (Finset.mem_range.mp hl)
    rw [pkf_dig 384 (K+1) _ a,pkf_dig 384 (K+1) _ b]
    ring
  rw [fd_eq,e,dig_pkf 384 (K+1) _ (fun i hi => ?_) i (by omega)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [fd_eq,fd_eq]
    ring
  have h : ∑ l ∈ Finset.range D.len, (dig 384 (D.A l) i*u l+dig 384 (D.B l) i*v l) ≤ ∑ l ∈ Finset.range D.len, 2*(2^86*2^290) := by
    refine Finset.sum_le_sum fun l hl => ?_
    obtain ⟨a,b⟩ := hD.fldA l (Finset.mem_range.mp hl) i (by omega)
    rw [fd_eq] at a b
    have q₁ := Nat.mul_le_mul a (hu l).le
    have q₂ := Nat.mul_le_mul b (hv l).le
    omega
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
  exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_right _ hD.len)) (by norm_num)
theorem cf_real (A i : ℕ) : (cf A i:ℝ) = (fd A (i+1):ℝ)-(fd A 0:ℝ) := zd_real _ _
/-- The signed combination, from the fields `i+1` and `0`. -/
theorem comb_real {D : Dz} {K dl : ℕ} (hD : DesOK D K dl) (u v : ℕ → ℕ) (hu : ∀ l, u l < 2^290) (hv : ∀ l, v l < 2^290) {i : ℕ} (hi : i < K) :
    (fd (∑ l ∈ Finset.range D.len, (u l*D.A l+v l*D.B l)) (i+1):ℝ)-(fd (∑ l ∈ Finset.range D.len, (u l*D.A l+v l*D.B l)) 0:ℝ) =
      ∑ l ∈ Finset.range D.len, ((cf (D.A l) i:ℝ)*u l+(cf (D.B l) i:ℝ)*v l) := by
  rw [field_comb hD u v hu hv (by omega : i+1 ≤ K),field_comb hD u v hu hv (Nat.zero_le K)]
  push_cast
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cf_real,cf_real]
  ring
theorem digF_lt (A i : ℕ) : digF A i < 2^288 := by
  rw [digF_eq]
  unfold dig
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
