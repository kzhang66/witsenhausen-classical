/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W19Good

public import WitsBenchmark.V21Far_M

/- Source module: W19Axes -/
@[expose] public section

/-! Marks built from the values of the axes, and Chebyshev series of packs. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Positions of the axes: all pairwise sums are different. -/
structure Ruler (N L : ℕ) where
  m : Fin N → ℕ
  room : ∀ i j, m i + m j < L
  inj : ∀ i j, m i = m j → i = j
  sidon : ∀ i j k l, m i + m j = m k + m l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

namespace Ruler
variable {N L : ℕ} (r : Ruler N L) (z : Fin N → ℝ)
open Classical in
noncomputable def lin (s : ℕ) : ℝ := if h : ∃ i, r.m i = s then z h.choose else 0
open Classical in
noncomputable def quad (s : ℕ) : ℝ :=
  if h : ∃ p : Fin N × Fin N, r.m p.1 + r.m p.2 = s then z h.choose.1 * z h.choose.2 else 0

theorem lin_at (i : Fin N) : r.lin z (r.m i) = z i := by
  have h : ∃ k, r.m k = r.m i := ⟨i,rfl⟩
  unfold lin
  rw [dif_pos h,r.inj _ _ h.choose_spec]
theorem quad_at (i j : Fin N) : r.quad z (r.m i+r.m j) = z i*z j := by
  have h : ∃ p : Fin N × Fin N, r.m p.1 + r.m p.2 = r.m i + r.m j := ⟨(i,j),rfl⟩
  unfold quad
  rw [dif_pos h]
  rcases r.sidon _ _ _ _ h.choose_spec with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,mul_comm]

noncomputable def marks (hz : ∀ i, |z i| ≤ 1) : Marks L where
  μ := r.lin z
  ν := r.quad z
  on := fun s => ∃ i, r.m i = s
  μ_le := fun s => by
    unfold lin
    split_ifs with h
    · exact hz _
    · simp
  ν_le := fun s => by
    unfold quad
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_one₀ (hz _) (abs_nonneg _) (hz _)
    · simp
  room := by
    rintro s t ⟨i,rfl⟩ ⟨j,rfl⟩
    exact r.room i j
  mul := by
    rintro s t ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [r.quad_at,r.lin_at,r.lin_at]
end Ruler

def rulerCheck (N L : ℕ) (m : Fin N → ℕ) : Bool :=
  decide ((∀ i j, m i + m j < L) ∧ (∀ i j, m i = m j → i = j) ∧
    ∀ i j k l, m i + m j = m k + m l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
def Ruler.of {N L : ℕ} (m : Fin N → ℕ) (h : rulerCheck N L m = true) : Ruler N L :=
  have h' := of_decide_eq_true h
  ⟨m,h'.1,h'.2.1,h'.2.2⟩

def pos10 : Fin 10 → ℕ := ![0,1,6,10,23,26,34,41,53,55]
def pos13 : Fin 13 → ℕ := ![0,2,5,25,37,43,59,70,85,89,98,99,106]
def ruler10 : Ruler 10 111 := Ruler.of pos10 (by decide +kernel)
def ruler13 : Ruler 13 213 := Ruler.of pos13 (by decide +kernel)

/-- A pack with one linear digit `k` in slot `s`. -/
def Shape.axis (S : Shape) (s : ℕ) (k : ℤ) : Q := ⟨0,k*(2^(S.F.k+1):ℤ)^s,0,k.natAbs,0,1⟩

theorem axis_ok {S : Shape} (M : Marks S.L) {s : ℕ} (hs : M.on s) (hL : s < S.L) {c : ℝ} {k : ℤ}
    (hc : |c*2^56-k| ≤ 1) : Mem S M 56 (c*M.μ s) (S.axis s k) := by
  refine ⟨fun t => if t = s then k else 0,fun _ => 0,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases h : t = s
    · exact h ▸ hs
    · simp [h] at ht
  · unfold Shape.axis enc
    rw [sum_eq_single_of_mem s (mem_range.mpr hL) (fun t _ ht => by simp [ht])]
    simp
  · simp [Shape.axis,enc]
  · unfold Shape.axis norm1
    rw [sum_eq_single_of_mem s (mem_range.mpr hL) (fun t _ ht => by simp [ht])]
    simp
  · simp [Shape.axis,norm1]
  · have h₁ : pair S.L M.μ (fun t => if t = s then k else 0) = k*M.μ s := by
      unfold pair
      rw [sum_eq_single_of_mem s (mem_range.mpr hL) (fun t _ ht => by simp [ht])]
      simp
    have h₂ : pair S.L M.ν (fun _ => (0:ℤ)) = 0 := by simp [pair]
    rw [h₁,h₂]
    unfold Shape.axis
    simp only [Int.cast_zero,zero_add,add_zero,Nat.cast_one]
    have h₃ : c*M.μ s*2^56-(k:ℝ)*M.μ s = (c*2^56-k)*M.μ s := by ring
    rw [h₃,abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _) (M.μ_le s)

/-! ### Chebyshev series -/
/-- Same recursion as the profile polynomials. -/
noncomputable def chebR : ℕ → ℝ → ℝ
  | 0,_ => 1
  | 1,x => x
  | n+2,x => 2*x*chebR (n+1) x-chebR n x

/-- `∑ T_{k+i}(x) c_i` for real coefficients. -/
noncomputable def seriesR (x : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | _,_,0 => 0
  | k,c,n+1 => chebR k x*c 0+seriesR x (k+1) (fun i => c (i+1)) n

variable {S : Shape} {M : Marks S.L}

/-- The packs of `T_0, ..., T_n`. -/
def Shape.chebs (S : Shape) (x : Q) : ℕ → Q → Q → List Q
  | 0,_,_ => []
  | n+1,A,B => A.force fun A => A :: S.chebs x n B (S.tidy (((S.mul x B).times 2).sub A))

theorem chebs_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) (n k : ℕ)
    {A B : Q} (hA : Mem S M 56 (chebR k x) A) (hB : Mem S M 56 (chebR (k+1) x) B) :
    HasL S M 56 (fun i => chebR (k+i) x) (S.chebs X n A B) := by
  induction n generalizing k A B with
  | zero => trivial
  | succ n ih =>
    unfold Shape.chebs
    rw [Q.force_eq]
    refine ⟨by simpa using hA,?_⟩
    have h₁ : Mem S M 56 (chebR (k+2) x) (S.tidy (((S.mul X B).times 2).sub A)) := by
      have h₂ := (((hx.times' hS hs hB).times 2).sub hA).tidy hS
      have h₃ : ((2:ℤ):ℝ)*(x*chebR (k+1) x)-chebR k x = chebR (k+2) x := by
        rw [chebR]
        push_cast
        ring
      rwa [h₃] at h₂
    have h₄ := ih (k+1) hB h₁
    simpa [Nat.add_assoc,Nat.add_comm 1] using h₄

/-- Sum of constants times packs; the constants are known to one unit at scale `2^60`. -/
def lcomb : List ℤ → List Q → Q
  | c::cs,P::l => ((P.times c).pad P.mag).add (lcomb cs l)
  | _,_ => zeroQ
/-- `∑ c_i y_i`. -/
noncomputable def lsum : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | _,_,0 => 0
  | c,y,n+1 => c 0*y 0+lsum (fun i => c (i+1)) (fun i => y (i+1)) n
def Near (c : ℕ → ℝ) : List ℤ → Prop
  | [] => True
  | k::l => |c 0*2^60-k| ≤ 1 ∧ Near (fun i => c (i+1)) l

theorem lcomb_ok {c y : ℕ → ℝ} {k : List ℤ} {l : List Q} (hc : Near c k) (hl : HasL S M 56 y l)
    (h : k.length ≤ l.length) : Mem S M (56+60) (lsum c y k.length) (lcomb k l) := by
  induction k generalizing c y l with
  | nil => simpa [lsum,lcomb] using zeroQ_ok S M (56+60)
  | cons a k ih =>
    cases l with
    | nil => simp at h
    | cons P l =>
      have h₁ := hl.1.coefs hc.1
      have h₂ := ih hc.2 hl.2 (by simpa using h)
      have h₃ := h₁.add h₂
      simp only [List.length_cons,lsum,lcomb]
      rwa [mul_comm (y 0)] at h₃

theorem lsum_cheb (x : ℝ) (c : ℕ → ℝ) (k n : ℕ) :
    lsum c (fun i => chebR (k+i) x) n = seriesR x k c n := by
  induction n generalizing k c with
  | zero => rfl
  | succ n ih =>
    simp only [lsum,seriesR,add_zero]
    rw [mul_comm,←ih]
    congr 2
    funext i
    congr 1
    omega

/-- A curve in the parameter: constants against the common list of Chebyshev packs. -/
def Shape.curve (S : Shape) (T : List Q) (c : List ℤ) : Q := S.down 60 (lcomb c T)
theorem curve_ok (hS : S.Fits) {x : ℝ} {T : List Q} (hT : HasL S M 56 (fun i => chebR i x) T)
    {c : ℕ → ℝ} {k : List ℤ} (hc : Near c k) (h : k.length ≤ T.length) :
    Mem S M 56 (seriesR x 0 c k.length) (S.curve T k) := by
  have h₁ := lcomb_ok hc hT h
  have h₂ := lsum_cheb x c 0 k.length
  simp only [Nat.zero_add] at h₂
  rw [h₂] at h₁
  exact Mem.down hS (by have := hS.wide; omega) h₁

/-- A Chebyshev series whose argument and coefficients are packs. -/
def Shape.poly (S : Shape) (v : Q) : List Q → Q → Q → Q → Q
  | [],_,_,o => o
  | c::l,A,B,o => (o.add (S.mul c A)).force fun o => A.force fun A =>
      S.poly v l B (S.tidy (((S.mul v B).times 2).sub A)) o
theorem poly_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) {c : ℕ → ℝ}
    {l : List Q} (hl : HasL S M 56 c l) (k : ℕ) {A B O : Q} {o : ℝ} (hA : Mem S M 56 (chebR k x) A)
    (hB : Mem S M 56 (chebR (k+1) x) B) (hO : Mem S M 56 o O) :
    Mem S M 56 (o+seriesR x k c l.length) (S.poly X l A B O) := by
  induction l generalizing k c A B o O with
  | nil => simpa [seriesR,Shape.poly] using hO
  | cons P l ih =>
    unfold Shape.poly
    rw [Q.force_eq,Q.force_eq]
    have h₁ : Mem S M 56 (chebR (k+2) x) (S.tidy (((S.mul X B).times 2).sub A)) := by
      have h₂ := (((hx.times' hS hs hB).times 2).sub hA).tidy hS
      have h₃ : ((2:ℤ):ℝ)*(x*chebR (k+1) x)-chebR k x = chebR (k+2) x := by
        rw [chebR]
        push_cast
        ring
      rwa [h₃] at h₂
    have h₂ := hO.add (hl.1.times' hS hs hA)
    have h₃ := ih hl.2 (k+1) hB h₁ h₂
    simp only [List.length_cons,seriesR]
    rwa [add_assoc,mul_comm (c 0)] at h₃

end W19
end

/- Source module: W19Node -/
@[expose] public section

/-! Packs of the quadrature nodes of one cell: position, weight, logarithm and signal. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Integer data of a node `u` with rule weight `w`: `u`, `(1-u)/2`, `(1+u)/2` at scale `2^56`,
and `w/10`, `w` at scale `2^62`. -/
structure Node where
  u : ℤ
  p : ℤ
  q : ℤ
  w : ℤ
structure NodeOK (N : Node) (u w : ℝ) : Prop where
  hu : |u*2^56-N.u| ≤ 1
  p : |(1-u)/2*2^56-N.p| ≤ 1
  q : |(1+u)/2*2^56-N.q| ≤ 1
  hw : |w/10*2^62-N.w| ≤ 1
  pos : 0 ≤ w

/-- Packs of one cell: left end, length, inverse length, end displacements, the constant shift of
the signal, and the coefficients of the profile. -/
structure Geo where
  l : Q
  gap : Q
  ginv : Q
  d0 : Q
  d1 : Q
  shift : Q
  coef : List Q
structure GeoOK (S : Shape) (M : Marks S.L) (G : Geo) (l r d₀ d₁ sh : ℝ) (c : ℕ → ℝ) : Prop where
  hl : Mem S M 56 l G.l
  gap : Mem S M 56 (r-l) G.gap
  ginv : Mem S M 56 (1/(r-l)) G.ginv
  d0 : Mem S M 56 d₀ G.d0
  d1 : Mem S M 56 d₁ G.d1
  shift : Mem S M 56 sh G.shift
  coef : HasL S M 56 c G.coef
  ne : r-l ≠ 0

noncomputable def mixR (d₀ d₁ u : ℝ) : ℝ := (1-u)/2*d₀+(1+u)/2*d₁
/-- Position, argument and signal, given the displacement `μ` of the node. -/
noncomputable def posR (l r μ u : ℝ) : ℝ := l+(1+u)/2*(r-l)+μ
noncomputable def argR (l r μ u : ℝ) : ℝ := 2*(μ*(1/(r-l)))+u
noncomputable def sigR (l r μ sh : ℝ) (c : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  seriesR (argR l r μ u) 0 c n+sh

/-- The position is the affine image of the node on the displaced cell. -/
theorem posR_eq (l r d₀ d₁ u : ℝ) :
    posR l r (mixR d₀ d₁ u) u = ((r+d₁)-(l+d₀))/2*u+((l+d₀)+(r+d₁))/2 := by
  unfold posR mixR
  ring
/-- The argument is the coordinate of the position in the undisplaced cell. -/
theorem argR_eq (l r μ u : ℝ) (h : r-l ≠ 0) :
    argR l r μ u = 2*(posR l r μ u-l)/(r-l)-1 := by
  unfold argR posR
  field_simp
  ring

variable (S : Shape)
def lin2 (p q : ℤ) (A B : Q) : Q := S.down 56 (((A.times p).pad (1*A.mag)).add ((B.times q).pad (1*B.mag)))
def Geo.mix (G : Geo) (N : Node) : Q := lin2 S N.p N.q G.d0 G.d1
def Geo.pos (G : Geo) (N : Node) (m : Q) : Q :=
  (G.l.add (S.down 56 ((G.gap.times N.q).pad (1*G.gap.mag)))).add m
def Geo.arg (G : Geo) (N : Node) (m : Q) : Q := ((S.mul m G.ginv).times 2).add ⟨N.u,0,0,0,0,1⟩
def Geo.sig (G : Geo) (N : Node) (m : Q) : Q :=
  (G.arg S N m).force fun v => S.tidy ((S.poly v G.coef unitQ v zeroQ).add G.shift)
def twoPct : ℤ := -92233720368547758   -- -0.02 * 2^62
def Shape.logW (S : Shape) (x : Q) : Q := S.near twoPct 62 (S.mul x x)
def Geo.weight (G : Geo) (N : Node) : Q := S.near N.w 62 ((G.gap.add G.d1).sub G.d0)

variable {S : Shape} {M : Marks S.L} {G : Geo} {N : Node}
variable {l r d₀ d₁ sh u w : ℝ} {c : ℕ → ℝ}

theorem lin2_ok (hS : S.Fits) {x y a b : ℝ} {p q : ℤ} {A B : Q} (hA : Mem S M 56 x A)
    (hB : Mem S M 56 y B) (hp : |a*2^56-p| ≤ 1) (hq : |b*2^56-q| ≤ 1) :
    Mem S M 56 (x*a+y*b) (lin2 S p q A B) :=
  Mem.down hS (by have := hS.wide; omega)
    ((hA.coefn (n:=1) (by simpa using hp)).add (hB.coefn (n:=1) (by simpa using hq)))

theorem mix_ok (hS : S.Fits) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w) :
    Mem S M 56 (mixR d₀ d₁ u) (G.mix S N) := by
  have h := lin2_ok hS hG.d0 hG.d1 hN.p hN.q
  have he : d₀*((1-u)/2)+d₁*((1+u)/2) = mixR d₀ d₁ u := by unfold mixR; ring
  rwa [he] at h

theorem pos_ok (hS : S.Fits) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w) {μ : ℝ} {m : Q}
    (hm : Mem S M 56 μ m) : Mem S M 56 (posR l r μ u) (G.pos S N m) := by
  have h := (hG.hl.add (Mem.down hS (by have := hS.wide; omega)
    (hG.gap.coefn (n:=1) (by simpa using hN.q)))).add hm
  have he : l+(r-l)*((1+u)/2)+μ = posR l r μ u := by unfold posR; ring
  rwa [he] at h

theorem sigQ_ok (hS : S.Fits) (hs : S.s = 56) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w)
    {μ : ℝ} {m : Q} (hm : Mem S M 56 μ m) :
    Mem S M 56 (sigR l r μ sh c G.coef.length u) (G.sig S N m) := by
  have hv : Mem S M 56 (argR l r μ u) (G.arg S N m) := by
    have h₁ := (hm.times' hS hs hG.ginv).times 2
    have h₂ : Mem S M 56 u ⟨N.u,0,0,0,0,1⟩ := Mem.const S M 56 (by simpa using hN.hu)
    have h₃ := h₁.add h₂
    have he : ((2:ℤ):ℝ)*(μ*(1/(r-l)))+u = argR l r μ u := by
      unfold argR
      push_cast
      ring
    rwa [he] at h₃
  unfold Geo.sig
  rw [Q.force_eq]
  have h₁ := poly_ok hS hs hv hG.coef 0 (A:=unitQ) (by simpa [chebR] using unitQ_ok S M)
    (by simpa [chebR] using hv) (zeroQ_ok S M 56)
  rw [zero_add] at h₁
  exact (h₁.add hG.shift).tidy hS

theorem logW_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) :
    Mem S M 56 (-0.02*x^2) (S.logW X) := by
  have h := (hx.times' hS hs hx).near56 hS (c:=-0.02) (k:=twoPct) (by norm_num [twoPct,abs_le])
  have he : x*x*(-0.02) = -0.02*x^2 := by ring
  rwa [he] at h

theorem weight_ok (hS : S.Fits) (hG : GeoOK S M G l r d₀ d₁ sh c) (hN : NodeOK N u w) :
    Mem S M 56 (((r+d₁)-(l+d₀))*(w/10)) (G.weight S N) := by
  have h := ((hG.gap.add hG.d1).sub hG.d0).near56 hS hN.hw
  have he : r-l+d₁-d₀ = (r+d₁)-(l+d₀) := by ring
  rwa [he] at h

/-! ### Moments of a cell -/
/-- `z, z p, z p^2, ...`. -/
def Shape.pows (S : Shape) (p : Q) : ℕ → Q → List Q
  | 0,_ => []
  | n+1,z => z.force fun z => z :: S.pows p n (S.mul z p)
theorem pows_ok (hS : S.Fits) (hs : S.s = 56) {x z : ℝ} {X Z : Q} (hx : Mem S M 56 x X) (n : ℕ)
    (hz : Mem S M 56 z Z) : HasL S M 56 (fun m => z*x^m) (S.pows X n Z) ∧
      (S.pows X n Z).length = n := by
  induction n generalizing z Z with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    unfold Shape.pows
    rw [Q.force_eq]
    have h := ih (hz.times' hS hs hx)
    refine ⟨⟨by simpa using hz,?_⟩,by rw [List.length_cons,h.2]⟩
    have he : (fun m => z*x^(m+1)) = fun m => z*x*x^m := by
      funext m
      rw [pow_succ]
      ring
    rw [he]
    exact h.1

theorem HasL.zip {e : ℕ} {x y : ℕ → ℝ} {A B : List Q} (hA : HasL S M e x A) (hB : HasL S M e y B) :
    HasL S M e (fun m => x m+y m) (List.zipWith Q.add A B) := by
  induction A generalizing x y B with
  | nil => simp [HasL]
  | cons P A ih =>
    cases B with
    | nil => simp [HasL]
    | cons R B => exact ⟨hA.1.add hB.1,ih hA.2 hB.2⟩
theorem HasL.tidy (hS : S.Fits) {x : ℕ → ℝ} {A : List Q} (hA : HasL S M 56 x A) :
    HasL S M 56 x (A.map S.tidy) := by
  induction A generalizing x with
  | nil => trivial
  | cons P A ih => exact ⟨hA.1.tidy hS,ih hA.2⟩

/-- Sum over the nodes of lists of packs. -/
def sumLists : List (List Q) → List Q → List Q
  | [],a => a
  | l::t,a => forceL (List.zipWith Q.add a l) fun a => sumLists t a
theorem sumLists_ok {n : ℕ} (t : List (List Q)) {x : ℕ → ℕ → ℝ}
    (h : ∀ k (hk : k < t.length), HasL S M 56 (x k) t[k] ∧ t[k].length = n) {y : ℕ → ℝ} {a : List Q}
    (ha : HasL S M 56 y a) (hn : a.length = n) :
    HasL S M 56 (fun m => y m+∑ k ∈ range t.length, x k m) (sumLists t a) ∧
      (sumLists t a).length = n := by
  induction t generalizing x y a with
  | nil => simpa [sumLists] using ⟨ha,hn⟩
  | cons l t ih =>
    unfold sumLists
    rw [forceL_eq]
    have h₀ := h 0 (by simp)
    have h₁ := ha.zip h₀.1
    have h₂ : (List.zipWith Q.add a l).length = n := by
      rw [List.length_zipWith,hn]
      have := h₀.2
      simp at this
      rw [this,Nat.min_self]
    have h₃ := ih (x:=fun k => x (k+1)) (fun k hk => by
      have := h (k+1) (by simpa using hk)
      simpa using this) h₁ h₂
    refine ⟨?_,h₃.2⟩
    have he : (fun m => y m+∑ k ∈ range (l::t).length, x k m) =
        fun m => y m+x 0 m+∑ k ∈ range t.length, x (k+1) m := by
      funext m
      rw [List.length_cons,sum_range_succ']
      ring
    rw [he]
    exact h₃.1

theorem Mem.linear {e : ℕ} {x : ℝ} {A : Q} (h : Mem S M e x A) (a : ℤ) :
    ∃ y, Mem S M e y ⟨a,A.b,0,A.w,0,0⟩ := by
  obtain ⟨y,hy⟩ := h.straight
  have h₁ := hy.move (A.a-a)
  refine ⟨y-((A.a-a:ℤ):ℝ)/2^e,?_⟩
  have he : A.straight.a-(A.a-a) = a := by simp [Q.straight]
  rw [he] at h₁
  exact h₁

end W19
end
