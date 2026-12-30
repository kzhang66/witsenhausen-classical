/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W19Node



/- Source module: W19Cell -/
@[expose] public section

/-! The stored data of one cell, computed from its geometry. -/
namespace W19
open Finset
set_option autoImplicit false
variable {S : Shape} {M : Marks S.L}

/-- Weight, logarithm and signal of every node. -/
def Geo.nodes (S : Shape) (G : Geo) (ns : List Node) : List (Q × Q × Q) :=
  ns.map fun N => (G.mix S N).force fun m =>
    (G.weight S N).force fun w => (S.tidy (S.logW (G.pos S N m))).force fun x =>
    (G.sig S N m).force fun s => (w,x,s)

def maxN {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) : ℕ := l.foldl (fun n x => max n (f x)) a
def maxZ {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) : ℤ := l.foldl (fun n x => max n (f x)) a
theorem maxN_ge {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ maxN f l a ∧ ∀ x ∈ l, f x ≤ maxN f l a := by
  induction l generalizing a with
  | nil => simp [maxN]
  | cons y l ih =>
    have h := ih (max a (f y))
    refine ⟨(le_max_left _ _).trans h.1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h.1
    · exact h.2 x hx
theorem maxZ_ge {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    a ≤ maxZ f l a ∧ ∀ x ∈ l, f x ≤ maxZ f l a := by
  induction l generalizing a with
  | nil => simp [maxZ]
  | cons y l ih =>
    have h := ih (max a (f y))
    refine ⟨(le_max_left _ _).trans h.1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h.1
    · exact h.2 x hx

/-- The reference logarithm: the linear part of a weighted mean, with constant `m₀`. -/
def tauSum : List ℕ → List (Q × Q × Q) → Q
  | w::ws,n::P => ((n.2.1.straight).times w).add (tauSum ws P)
  | _,_ => zeroQ
def mkCell (S : Shape) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) : Cell :=
  let c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2
  (⟨um,c.b,0,c.w,0,0⟩ : Q).force fun U =>
  (S.down 56 (tauSum ws P)).force fun t =>
  (⟨m₀,t.b,0,t.w,0,0⟩ : Q).force fun tau =>
  forceL (P.map fun n => S.tidy (n.2.2.sub U)) fun be =>
  forceL ((sumLists (List.zipWith (fun (n : Q × Q × Q) (p : Q) =>
    S.pows (p.times 4) (MS+5) (S.mul n.1 (S.gexp ((n.2.1.sub tau).add (S.sq p))))) P be)
      (List.replicate (MS+5) zeroQ)).map S.tidy) fun mu =>
  ⟨U,tau,mu,maxN Q.mag be 0,bz,(mu.getD 0 zeroQ).mag,maxZ (fun n => n.2.1.a+n.2.1.dev) P (-(2^70))⟩

/-- Some real number belongs to the pack. -/
def Good (S : Shape) (M : Marks S.L) (A : Q) : Prop := ∃ y, Mem S M 0 y A
theorem Mem.rescale {e : ℕ} (e' : ℕ) {x : ℝ} {A : Q} (h : Mem S M e x A) :
    Mem S M e' (x*2^e/2^e') A := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  rwa [div_mul_cancel₀ _ (by positivity : (2:ℝ)^e' ≠ 0)]
theorem Mem.good {e : ℕ} {x : ℝ} {A : Q} (h : Mem S M e x A) : Good S M A := ⟨_,h.rescale 0⟩
theorem Good.mem {A : Q} (h : Good S M A) (e : ℕ) : ∃ x, Mem S M e x A := by
  obtain ⟨y,hy⟩ := h
  exact ⟨_,hy.rescale e⟩

theorem tauSum_ok (ws : List ℕ) (P : List (Q × Q × Q)) (h : ∀ n ∈ P, Good S M n.2.1) :
    Good S M (tauSum ws P) := by
  induction P generalizing ws with
  | nil => cases ws <;> exact ⟨0,zeroQ_ok S M 0⟩
  | cons n P ih =>
    cases ws with
    | nil => exact ⟨0,zeroQ_ok S M 0⟩
    | cons w ws =>
      obtain ⟨x,hx⟩ := h n List.mem_cons_self
      obtain ⟨y,hy⟩ := hx.straight
      obtain ⟨z,hz⟩ := ih ws fun a ha => h a (List.mem_cons_of_mem _ ha)
      exact ⟨_,(hy.times w).add hz⟩

/-- Real data of the nodes: `W` includes the exponential of the logarithm. -/
theorem mkCell_ok (hS : S.Fits) (hs : S.s = 56) {MS bz : ℕ} {um m₀ : ℤ} {ws : List ℕ}
    {P : List (Q × Q × Q)} {w x s : ℕ → ℝ}
    (hP : Fam 48 P (fun k n => Mem S M 56 (w k) n.1 ∧ Mem S M 56 (x k) n.2.1 ∧ Mem S M 56 (s k) n.2.2))
    (hw : ∀ k, 0 ≤ w k) :
    ∃ U τ : ℝ, (∀ k < 48, |s k-U| *2^56 ≤ (mkCell S MS um m₀ ws bz P).b) ∧
      (∀ k < 48, x k*2^56 ≤ (mkCell S MS um m₀ ws bz P).lx) ∧
      CellOK S M MS (mkCell S MS um m₀ ws bz P) U τ
        (fun k => w k*Real.exp (x k)*Real.exp (-((s k-U)^2/2)-τ)) (fun k => s k-U) := by
  have hf56 : 56 ≤ S.F.k := by have := hS.wide; omega
  have mem : ∀ n ∈ P, ∃ k < 48, Mem S M 56 (w k) n.1 ∧ Mem S M 56 (x k) n.2.1 ∧
      Mem S M 56 (s k) n.2.2 := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hn
    exact ⟨k,hP.1 ▸ hk,hP.2 k hk⟩
  -- centre
  have h24 : 24 < P.length := by rw [hP.1]; norm_num
  have hc : P.getD 24 (zeroQ,zeroQ,zeroQ) = P[24] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h24]
    rfl
  set c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2 with hcc
  have hcm : Mem S M 56 (s 24) c := by rw [hcc,hc]; exact (hP.2 24 h24).2.2
  obtain ⟨U,hU⟩ := hcm.linear um
  -- reference logarithm
  obtain ⟨t₀,ht₀⟩ := (tauSum_ok (S:=S) (M:=M) ws P fun n hn => by
    obtain ⟨k,_,h⟩ := mem n hn
    exact h.2.1.good).mem (56+56)
  obtain ⟨τ,hτ⟩ := (Mem.down hS hf56 ht₀).linear m₀
  set Uq : Q := ⟨um,c.b,0,c.w,0,0⟩ with hUq
  set tq : Q := ⟨m₀,(S.down 56 (tauSum ws P)).b,0,(S.down 56 (tauSum ws P)).w,0,0⟩ with htq
  set be := P.map fun n => S.tidy (n.2.2.sub Uq) with hbe
  have fbe : Fam 48 be (fun k p => Mem S M 56 (s k-U) p) :=
    hP.map _ fun k n _ h => (h.2.2.sub hU).tidy hS
  set ls := List.zipWith (fun (n : Q × Q × Q) (p : Q) =>
    S.pows (p.times 4) (MS+5) (S.mul n.1 (S.gexp ((n.2.1.sub tq).add (S.sq p))))) P be with hls
  set z : ℕ → ℝ := fun k => w k*Real.exp (x k)*Real.exp (-((s k-U)^2/2)-τ) with hz
  have fls : Fam 48 ls (fun k l => HasL S M 56 (fun m => z k*(4*(s k-U))^m) l ∧ l.length = MS+5) := by
    refine hP.zip fbe _ fun k n p _ h hp => ?_
    have h₁ := h.1.times' hS hs (((h.2.1.sub hτ).add (hp.sq hS hs)).gexp hS hs)
    have h₂ : w k*Real.exp (x k-τ+-((s k-U)^2/2)) = z k := by
      simp only [hz]
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring
    rw [h₂] at h₁
    have h₃ : Mem S M 56 (4*(s k-U)) (p.times 4) := by
      have := hp.times 4
      simpa using this
    exact pows_ok hS hs h₃ (MS+5) h₁
  have hzero : HasL S M 56 (fun _ => (0:ℝ)) (List.replicate (MS+5) zeroQ) := by
    generalize MS+5 = n
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨zeroQ_ok S M 56,ih⟩
  have hsum := sumLists_ok (n:=MS+5) ls (x:=fun k m => z k*(4*(s k-U))^m) (fun k hk => fls.2 k hk) hzero
    List.length_replicate
  set mu := (sumLists ls (List.replicate (MS+5) zeroQ)).map S.tidy with hmu
  have hmu₁ : HasL S M 56 (fun m => ∑ k : Fin 48, z k*(4*(s k-U))^m) mu := by
    have h₁ := hsum.1.tidy hS
    rw [fls.1] at h₁
    have he : (fun m => (0:ℝ)+∑ k ∈ range 48, z k*(4*(s k-U))^m) =
        fun m => ∑ k : Fin 48, z k*(4*(s k-U))^m := by
      funext m
      rw [zero_add,Finset.sum_range]
    rwa [he] at h₁
  have hmu₂ : mu.length = MS+5 := by rw [hmu,List.length_map,hsum.2]
  have hE : mkCell S MS um m₀ ws bz P =
      ⟨Uq,tq,mu,maxN Q.mag be 0,bz,(mu.getD 0 zeroQ).mag,maxZ (fun n => n.2.1.a+n.2.1.dev) P (-(2^70))⟩ := by
    unfold mkCell
    simp only [Q.force_eq,forceL_eq]
    rfl
  have hb : ∀ k < 48, |s k-U| *2^56 ≤ ((maxN Q.mag be 0:ℕ):ℝ) := by
    intro k hk
    have hk' : k < be.length := fbe.1.symm ▸ hk
    have h₁ := (fbe.2 k hk').abs
    have h₂ := (maxN_ge Q.mag be 0).2 _ (List.getElem_mem hk')
    exact h₁.trans (by exact_mod_cast h₂)
  have hz₀ : ∀ k, 0 ≤ z k := fun k => by
    have := hw k
    simp only [hz]
    positivity
  refine ⟨U,τ,?_,?_,?_⟩
  · rw [hE]
    exact hb
  · rw [hE]
    intro k hk
    have hk' : k < P.length := hP.1.symm ▸ hk
    have h₁ := (abs_le.mp (hP.2 k hk').2.1.dev).2
    have h₂ := (maxZ_ge (fun n : Q × Q × Q => n.2.1.a+n.2.1.dev) P (-(2^70))).2 _ (List.getElem_mem hk')
    have h₃ : (((P[k].2.1.a+P[k].2.1.dev:ℤ)):ℝ) ≤
        ((maxZ (fun n : Q × Q × Q => n.2.1.a+n.2.1.dev) P (-(2^70)):ℤ):ℝ) := by exact_mod_cast h₂
    push_cast at h₃
    refine le_trans ?_ h₃
    linarith
  · rw [hE]
    refine ⟨hU,hτ,hmu₁,hmu₂,fun k => hz₀ k,fun k => hb k k.isLt,?_⟩
    cases hm : mu with
    | nil => rw [hm] at hmu₂; simp at hmu₂
    | cons p l =>
      rw [hm] at hmu₁
      have h₁ := hmu₁.1.abs
      have h₂ : ∑ k : Fin 48, z k*(4*(s k-U))^0 = ∑ k : Fin 48, z k := by simp
      beta_reduce at h₁
      rw [h₂,abs_of_nonneg (sum_nonneg fun (k : Fin 48) _ => hz₀ k)] at h₁
      simpa using h₁

end W19
end

/- Source module: FinSite_T_M -/
@[expose] public section

/-! ### FinSite_T -/
section
/-! Final assembly of one panel, part 1.
* The segments of a panel cover the mesh `Icc (-57H) (57H)` one after the other (`mesh_segs`).
* The totals of the segments, as given by `segment_ok`, are added over all segments; for a site of
  cell `i` this gives `exp(-β^2/2) * Σ_j siteV * speed` over the whole mesh (`siteVal_ok`). Rows of
  segments that do not observe cell `i` are covered by `RowGood.farSite` (one unit per row). -/
namespace W19
open Finset
set_option autoImplicit false

/-! ### Consecutive segments -/
/-- `l` covers the rows `a, a+1, ..., b-1`, one segment after the other, nothing omitted. -/
def chainOK : ℤ → List Seg → ℤ → Bool
  | a,[],b => decide (a = b)
  | a,g::l,b => decide (g.j0 = a) && chainOK (a+(g.n:ℤ)) l b

theorem chain_sum (f : ℤ → ℝ) (l : List Seg) (a b : ℤ) (h : chainOK a l b = true) :
    ∃ N : ℕ, b = a+(N:ℤ) ∧
      (l.map fun g => ∑ k ∈ range g.n, f (g.j0+(k:ℤ))).sum = ∑ k ∈ range N, f (a+(k:ℤ)) := by
  induction l generalizing a with
  | nil =>
    have hab : a = b := by simpa [chainOK] using h
    exact ⟨0,by rw [hab]; simp,by simp⟩
  | cons g l ih =>
    simp only [chainOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨N,hN,hs⟩ := ih _ h.2
    refine ⟨g.n+N,by rw [hN]; push_cast; ring,?_⟩
    rw [List.map_cons,List.sum_cons,hs,h.1,sum_range_add]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    ring

/-- The mesh `Icc (-57H) (57H)` as consecutive rows. -/
theorem mesh_range (H : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), f j = ∑ k ∈ range (114*H+1), f (-(57*H)+(k:ℤ)) := by
  have h : Finset.Icc (-(57*H):ℤ) (57*H) =
      (range (114*H+1)).image (fun k : ℕ => -(57*(H:ℤ))+(k:ℤ)) := by
    ext j
    rw [mem_Icc,mem_image]
    constructor
    · intro hj
      refine ⟨(j+57*H).toNat,?_,?_⟩
      · rw [mem_range]
        omega
      · omega
    · rintro ⟨k,hk,rfl⟩
      rw [mem_range] at hk
      constructor <;> omega
  rw [h,sum_image]
  intro x _ y _ hxy
  have hxy' : -(57*(H:ℤ))+(x:ℤ) = -(57*(H:ℤ))+(y:ℤ) := hxy
  omega

/-- Segments that cover the mesh: the mesh sum is the sum of the segment sums. -/
theorem mesh_segs (H : ℕ) (f : ℤ → ℝ) (l : List Seg) (h : chainOK (-(57*H)) l (57*H+1) = true) :
    ∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), f j =
      (l.map fun g => ∑ k ∈ range g.n, f (g.j0+(k:ℤ))).sum := by
  obtain ⟨N,hN,hs⟩ := chain_sum f l _ _ h
  have hN' : N = 114*H+1 := by omega
  rw [hs,mesh_range,hN']

/-! ### Segments with their totals -/
variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}

/-- What `segment_ok` says about every segment and its total. -/
def SegsOK (P : Panel) (M : Marks P.S.L) (D : Data) (Y J : ℤ → ℝ) : List Seg → List Total → Prop
  | [],[] => True
  | g::l,A::T => (TotalOK P M D Y J g 56 56 g.n A ∧
      ∀ k < g.n, RowGood P M D g (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (rowEval P g (g.j0+(k:ℤ)))) ∧
      SegsOK P M D Y J l T
  | [],_::_ => False
  | _::_,[] => False

/-- Kernel runs of the segments with stored totals. -/
def SegsRun (P : Panel) : List Seg → List Total → Prop
  | [],[] => True
  | g::l,A::T => (segOK P g = true ∧ (segment P g).ok = true ∧ segment P g = A) ∧ SegsRun P l T
  | [],_::_ => False
  | _::_,[] => False


/-! ### Lists of members -/
section lists
variable {S : Shape} {M : Marks S.L} {e : ℕ}

theorem Fam.hasL : ∀ {l : List Q} {n : ℕ} {x : ℕ → ℝ},
    Fam n l (fun m q => Mem S M e (x m) q) → HasL S M e x l ∧ l.length = n
  | [],n,x,h => ⟨trivial,h.1⟩
  | P::l,n,x,h => by
    obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨l.length,by rw [←h.1]; rfl⟩
    have h₀ : Mem S M e (x 0) P := h.2 0 (by simp)
    have h₁ : Fam n' l (fun m q => Mem S M e (x (m+1)) q) :=
      ⟨by have := h.1; simpa using this,fun m hm => h.2 (m+1) (by simpa using hm)⟩
    obtain ⟨h₂,h₃⟩ := Fam.hasL h₁
    exact ⟨⟨h₀,h₂⟩,by rw [List.length_cons,h₃]⟩

theorem Fam.getD {α : Type*} {n : ℕ} {l : List α} {R : ℕ → α → Prop} (h : Fam n l R) {i : ℕ}
    (hi : i < n) (d : α) : R i (l.getD i d) := by
  have hl : i < l.length := h.1 ▸ hi
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
  exact h.2 i hl

/-- `n` zeros. -/
def zeros (n : ℕ) : List Q := (List.range n).map fun _ => zeroQ

theorem zeros_ok (n : ℕ) : HasL S M e (fun _ => 0) (zeros n) ∧ (zeros n).length = n := by
  refine ⟨?_,by simp [zeros]⟩
  unfold zeros
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    exact ⟨zeroQ_ok S M e,by simpa [Function.comp_def] using ih⟩

theorem HasL.length_zip {A B : List Q} {n : ℕ} (hA : A.length = n) (hB : B.length = n) :
    (List.zipWith Q.add A B).length = n := by
  rw [List.length_zipWith,hA,hB,Nat.min_self]
end lists

theorem idxOf_get : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → l[l.idxOf a]? = some a
  | [],a,h => by simp at h
  | b::l,a,h => by
    by_cases hb : b = a
    · subst hb
      simp
    · rw [List.idxOf_cons_ne l hb]
      have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hb
        · exact h'
      simpa using idxOf_get ha

/-! ### Horner evaluation -/
/-- `Σ_m l[m] y^m`. -/
def horner (S : Shape) (y : Q) : List Q → Q
  | [] => zeroQ
  | P::l => P.add (S.mul (horner S y l) y)

theorem horner_ok {S : Shape} {M : Marks S.L} (hS : S.Fits) (hs : S.s = 56) {y : ℝ} {Y : Q}
    (hy : Mem S M 56 y Y) : ∀ {x : ℕ → ℝ} (l : List Q), HasL S M 56 x l →
    Mem S M 56 (∑ m ∈ range l.length, x m*y^m) (horner S Y l)
  | x,[],_ => by simpa [horner] using zeroQ_ok S M 56
  | x,P::l,h => by
    have h₁ := h.1.add ((horner_ok hS hs hy l h.2).times' hS hs hy)
    have he : ∑ m ∈ range (P::l).length, x m*y^m =
        x 0+(∑ m ∈ range l.length, x (m+1)*y^m)*y := by
      rw [List.length_cons,sum_range_succ',sum_mul]
      simp only [pow_zero,mul_one,pow_succ]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun m _ => ?_
      ring
    rw [he]
    exact h₁

/-! ### One site over all segments -/
/-- Coefficients and remainder of column `c` at observed cell `i` in the total of a segment. -/
def siteEntry (A : Total) (g : Seg) (i c : ℕ) : List Q × ℕ :=
  ((A.site.getD (g.site.idxOf i) []).getD c [],(A.rem.getD (g.site.idxOf i) []).getD c 0)

/-- Over all segments: summed coefficients and remainders where cell `i` is observed, and the
number of rows where it is not. -/
def siteAcc (MT i c : ℕ) : List Seg → List Total → List Q × ℕ × ℕ
  | [],_ => (zeros (MT+1),0,0)
  | _::_,[] => (zeros (MT+1),0,0)
  | g::l,A::T =>
    let r := siteAcc MT i c l T
    bif g.site.contains i then
      (List.zipWith Q.add (siteEntry A g i c).1 r.1,(siteEntry A g i c).2+r.2.1,r.2.2)
    else (r.1,r.2.1,g.n+r.2.2)

/-- The summand of the site sum. -/
noncomputable def siteTerm (P : Panel) (D : Data) (Y J : ℤ → ℝ) (i c : ℕ) (β : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-(β^2/2))*siteV D (Y j) i β*sP P D Y J j c i

theorem siteAcc_ok (hP : PanelOK P M D) {i c : ℕ} (hi : i < D.C) (hc : c < P.U) {β : ℝ}
    (hβ : |β| *2^56 ≤ (cellAt P i).bz) : ∀ (l : List Seg) (T : List Total), SegsOK P M D Y J l T →
    ∃ x : ℕ → ℝ, ∃ err far : ℝ, HasL P.S M 56 x (siteAcc P.MT i c l T).1 ∧
      (siteAcc P.MT i c l T).1.length = P.MT+1 ∧
      |err| *2^56 ≤ (siteAcc P.MT i c l T).2.1 ∧ |far| *2^56 ≤ (siteAcc P.MT i c l T).2.2 ∧
      (l.map fun g => ∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ))).sum =
        Real.exp (-(β^2/2))*(∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)+far
  | [],[],_ => by
    obtain ⟨h₁,h₂⟩ := zeros_ok (S:=P.S) (M:=M) (e:=56) (P.MT+1)
    exact ⟨fun _ => 0,0,0,h₁,h₂,by simp [siteAcc],by simp [siteAcc],by simp⟩
  | g::l,A::T,hS => by
    obtain ⟨⟨hT,hR⟩,hS'⟩ := hS
    obtain ⟨x',err',far',h₁,h₂,h₃,h₄,h₅⟩ := siteAcc_ok hP hi hc hβ l T hS'
    have hp : (0:ℝ) < 2^56 := by positivity
    cases hcon : g.site.contains i
    · -- the cell is not observed in this segment: every row is below one unit
      have e : siteAcc P.MT i c (g::l) (A::T) = ((siteAcc P.MT i c l T).1,(siteAcc P.MT i c l T).2.1,
          g.n+(siteAcc P.MT i c l T).2.2) := by simp only [siteAcc,hcon,cond_false]
      have hni : i ∉ g.site := fun h => by
        rw [List.contains_iff_mem.mpr h] at hcon
        exact Bool.false_ne_true hcon.symm
      have hfar : ∀ k < g.n, |siteTerm P D Y J i c β (g.j0+(k:ℤ))| *2^56 ≤ 1 := fun k hk =>
        (hR k hk).farSite i hi hni β hβ c hc
      have h₆ : |∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ))| *2^56 ≤ g.n := by
        calc _ ≤ (∑ k ∈ range g.n, |siteTerm P D Y J i c β (g.j0+(k:ℤ))|)*2^56 :=
              mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le
          _ = ∑ k ∈ range g.n, |siteTerm P D Y J i c β (g.j0+(k:ℤ))| *2^56 := sum_mul _ _ _
          _ ≤ ∑ k ∈ range g.n, (1:ℝ) := sum_le_sum fun k hk => hfar k (mem_range.mp hk)
          _ = g.n := by simp
      refine ⟨x',err',(∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ)))+far',?_,?_,?_,?_,?_⟩
      · rw [e]; exact h₁
      · rw [e]; exact h₂
      · rw [e]; exact h₃
      · rw [e]
        have h₇ := mul_le_mul_of_nonneg_right
          (abs_add_le (∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ))) far') hp.le
        push_cast
        linarith
      · rw [List.map_cons,List.sum_cons,h₅]
        ring
    · -- the cell is observed: the totals of the segment
      have e : siteAcc P.MT i c (g::l) (A::T) = (List.zipWith Q.add (siteEntry A g i c).1
          (siteAcc P.MT i c l T).1,(siteEntry A g i c).2+(siteAcc P.MT i c l T).2.1,
          (siteAcc P.MT i c l T).2.2) := by simp only [siteAcc,hcon,cond_true]
      have hmem : i ∈ g.site := List.contains_iff_mem.mp hcon
      have ha := List.idxOf_lt_length_of_mem hmem
      have hga := idxOf_get hmem
      have hs₂ := ((hT.site.getD ha []) i hga).getD hc []
      obtain ⟨hx,hlen⟩ := Fam.hasL hs₂
      have hr₂ := ((hT.rem.getD ha []) i hga).getD hc 0 |β| β (abs_nonneg β) hβ le_rfl
      have he₁ : |∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
          ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i| *2^56 ≤
          ((siteEntry A g i c).2:ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le)
          (le_trans (le_of_eq ?_) hr₂)
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [abs_mul]
        rfl
      refine ⟨fun m => (∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i)+x' m,
        (∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
          ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i)+err',
        far',?_,?_,?_,?_,?_⟩
      · rw [e]; exact hx.zip h₁
      · rw [e]; exact HasL.length_zip hlen h₂
      · rw [e]
        have h₇ := mul_le_mul_of_nonneg_right (abs_add_le (∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
          ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i) err') hp.le
        push_cast
        linarith
      · rw [e]; exact h₄
      · rw [List.map_cons,List.sum_cons,h₅]
        have key : ∀ k : ℕ, siteV D (Y (g.j0+(k:ℤ))) i β*sP P D Y J (g.j0+(k:ℤ)) c i =
            (∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i*(4*β)^m) +
            (siteV D (Y (g.j0+(k:ℤ))) i β - ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*
              sP P D Y J (g.j0+(k:ℤ)) c i := by
          intro k
          rw [sub_mul,sum_mul]
          have hs : ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i*(4*β)^m =
              ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m*sP P D Y J (g.j0+(k:ℤ)) c i :=
            sum_congr rfl fun m _ => by ring
          rw [hs]
          ring
        have hk : ∑ k ∈ range g.n, siteTerm P D Y J i c β (g.j0+(k:ℤ)) =
            Real.exp (-(β^2/2))*(∑ m ∈ range (P.MT+1),
              (∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i)*(4*β)^m +
              ∑ k ∈ range g.n, (siteV D (Y (g.j0+(k:ℤ))) i β -
                ∑ m ∈ range (P.MT+1), sC D Y (g.j0+(k:ℤ)) i m*(4*β)^m)*sP P D Y J (g.j0+(k:ℤ)) c i) := by
          unfold siteTerm
          simp only [mul_assoc (Real.exp (-(β^2/2)))]
          rw [←mul_sum]
          congr 1
          rw [sum_congr rfl fun k _ => key k,sum_add_distrib,sum_comm]
          congr 1
          refine sum_congr rfl fun m _ => ?_
          rw [sum_mul]
        rw [hk]
        have hs : ∑ m ∈ range (P.MT+1), ((∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*
            sP P D Y J (g.j0+(k:ℤ)) c i)+x' m)*(4*β)^m =
            ∑ m ∈ range (P.MT+1), (∑ k ∈ range g.n, sC D Y (g.j0+(k:ℤ)) i m*
              sP P D Y J (g.j0+(k:ℤ)) c i)*(4*β)^m + ∑ m ∈ range (P.MT+1), x' m*(4*β)^m := by
          rw [←sum_add_distrib]
          exact sum_congr rfl fun m _ => by ring
        rw [hs]
        ring
  | [],_::_,hS => absurd hS id
  | _::_,[],hS => absurd hS id

/-- The enclosure of `exp(-β^2/2) Σ_j siteV speed` at a site with offset pack `B`. -/
def siteVal (S : Shape) (B : Q) (r : List Q × ℕ × ℕ) : Q :=
  (S.mul ((horner S (B.times 4) r.1).pad r.2.1) (S.gexp (S.sq B))).pad r.2.2

theorem siteVal_ok (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsOK P M D Y J l T)
    (H : ℕ) (hch : chainOK (-(57*H)) l (57*H+1) = true) {i c : ℕ} (hi : i < D.C) (hc : c < P.U)
    {β : ℝ} {B : Q} (hB : Mem P.S M 56 β B) (hβ : |β| *2^56 ≤ (cellAt P i).bz) :
    Mem P.S M 56 (∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), siteTerm P D Y J i c β j)
      (siteVal P.S B (siteAcc P.MT i c l T)) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  rw [mesh_segs H _ l hch]
  obtain ⟨x,err,far,h₁,h₂,h₃,h₄,h₅⟩ := siteAcc_ok hP hi hc hβ l T hS
  rw [h₅]
  have h4 : Mem P.S M 56 (4*β) (B.times 4) := by
    have := hB.times 4
    push_cast at this
    exact this
  have hh := horner_ok hP.fits hP.s56 h4 _ h₁
  rw [h₂] at hh
  have ho := hh.weaken (y:=∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)
    (n:=(siteAcc P.MT i c l T).2.1) (by
      rw [show (∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)*2^56 -
        (∑ m ∈ range (P.MT+1), x m*(4*β)^m)*2^56 = err*2^56 by ring,abs_mul,abs_of_pos hp]
      exact h₃)
  have hE := (hB.sq hP.fits hP.s56).gexp hP.fits hP.s56
  have hm := ho.times' hP.fits hP.s56 hE
  refine hm.weaken ?_
  rw [show (Real.exp (-(β^2/2))*(∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)+far)*2^56 -
    ((∑ m ∈ range (P.MT+1), x m*(4*β)^m+err)*Real.exp (-(β^2/2)))*2^56 = far*2^56 by ring,
    abs_mul,abs_of_pos hp]
  exact h₄

end W19
end

/-! ### W19Base -/
section
/-! Evaluator for the cell data of a trial panel. Only definitions: the integer tables of the trial
(curves of the cuts, cell polynomials, lift matrix, speeds) are turned into the entries of `Panel`,
and compared with a stored panel. Values are packs at scale `2^56`. -/
namespace W19
set_option autoImplicit false

/-- Denominator of the coefficients of the trial tables. -/
def ordN : ℕ := 800000000000000000000

/-- Integer tables of a trial on one parameter window.
Axes: `0 .. n-1` the speeds, `n` the window, `n+1` the displacement of an observed node. -/
structure Table where
  /-- number of free cuts, number of cells minus one -/
  n : ℕ
  m : ℕ
  /-- slots of the `n+2` axes -/
  pos : List ℕ
  /-- radii of the speeds at scale `2^56`: `speed j = (rad j * z j + skew * z n)/2^56`. The small share
  `skew` of the window axis keeps the lowest digit of every pack different from zero; Lean hashes a
  number by its lowest 64 bits, so equal lowest digits make the kernel search its caches linearly -/
  rad : List ℕ
  skew : ℕ
  /-- observation offset `mid + wide*U` and argument `am + aw*U` of the curves at scale `2^56` -/
  wide : ℤ
  mid : ℤ
  aw : ℤ
  am : ℤ
  /-- free cut `j` is the right end of cell `sel j` -/
  sel : List ℕ
  /-- largest length of a coefficient list -/
  deg : ℕ
  cuts : List (List ℤ)
  cells : List (List (List ℤ))
  /-- lift matrix in units `2^-lexp` -/
  lift : List (List ℤ)
  lexp : ℕ
  nodes : List Node
  /-- levels of the logistic shift: linear forms in the first axes at scale `2^56` -/
  V : List (List ℤ)

/-- `f 0 + ... + f (n-1)`. -/
def sumQ (f : ℕ → Q) : ℕ → Q
  | 0 => zeroQ
  | n+1 => (sumQ f n).force fun A => (f n).force fun B => A.add B

def forceP {α : Sort*} : List (Q × Q × Q) → (List (Q × Q × Q) → α) → α
  | [],k => k []
  | P::l,k => P.1.force fun A => P.2.1.force fun B => P.2.2.force fun C => forceP l fun l => k ((A,B,C)::l)
theorem forceP_eq {α : Sort*} (l : List (Q × Q × Q)) (k : List (Q × Q × Q) → α) : forceP l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceP,Q.force_eq,Q.force_eq,Q.force_eq,ih]

namespace Table
variable (T : Table) (S : Shape)

/-- Coefficients at scale `2^60`. -/
def nums (l : List ℤ) : List ℤ := l.map fun c => c*2^60/(ordN:ℤ)
def at_ (j : ℕ) : ℕ := T.pos.getD j 0
def radOf (j : ℕ) : ℕ := T.rad.getD j 0
def cutOf (k : ℕ) : List ℤ := T.cuts.getD k []
def cellOf (i : ℕ) : List (List ℤ) := T.cells.getD i []
def liftOf (i c : ℕ) : ℤ := (T.lift.getD i []).getD c 0
def axis (j : ℕ) (k : ℤ) : Q := S.axis (T.at_ j) k
/-- The argument of the curves, and its Chebyshev packs. -/
def arg : Q := (T.axis S T.n T.aw).add ⟨T.am,0,0,0,0,1⟩
def chebs : List Q := (T.arg S).force fun x => S.chebs x T.deg unitQ x
/-- Displacement of cut `k`, and the bound of its size. -/
def vel (k : ℕ) : Q :=
  sumQ (fun j => bif Nat.beq (T.sel.getD j 0+1) k then (T.axis S j (T.radOf j)).add (T.axis S T.n T.skew)
    else zeroQ) T.n
def reach (k : ℕ) : ℕ :=
  (List.range T.n).foldl (fun s j => bif Nat.beq (T.sel.getD j 0+1) k then s+T.radOf j else s) 0
/-- Lift of the cell minus the observation offset. -/
def shift (i : ℕ) : Q :=
  (sumQ (fun j => (T.axis S j (T.liftOf i j*T.radOf j/2^T.lexp)).add
    (T.axis S T.n (T.liftOf i j*T.skew/2^T.lexp))) T.n).sub
    ((T.axis S T.n T.wide).add ⟨T.mid,0,0,0,0,1⟩)

def geo (Ts : List Q) (i : ℕ) : Geo :=
  let l := S.curve Ts (nums (T.cutOf i))
  let gap := (S.curve Ts (nums (T.cutOf (i+1)))).sub l
  ⟨l,gap,S.inv gap,T.vel S i,T.vel S (i+1),T.shift S i,(T.cellOf i).map fun c => S.curve Ts (nums c)⟩
def geoK {α : Sort*} (Ts : List Q) (i : ℕ) (k : Geo → α) : α :=
  (S.curve Ts (nums (T.cutOf i))).force fun l =>
  ((S.curve Ts (nums (T.cutOf (i+1)))).sub l).force fun gap =>
  (S.inv gap).force fun ginv => (T.vel S i).force fun d0 => (T.vel S (i+1)).force fun d1 =>
  (T.shift S i).force fun sh => forceL ((T.cellOf i).map fun c => S.curve Ts (nums c)) fun co =>
  k ⟨l,gap,ginv,d0,d1,sh,co⟩
theorem geoK_eq {α : Sort*} (Ts : List Q) (i : ℕ) (k : Geo → α) :
    T.geoK S Ts i k = k (T.geo S Ts i) := by
  unfold geoK geo
  simp only [Q.force_eq,forceL_eq]

/-! ### One cell -/
/-- Middle of the centres of the signals, largest logarithm, weights of the reference logarithm. -/
def midZ (P : List (Q × Q × Q)) : ℤ :=
  (maxZ (fun n => n.2.2.a) P (-(2^70))-maxZ (fun n => -n.2.2.a) P (-(2^70)))/2
def topZ (P : List (Q × Q × Q)) : ℤ := maxZ (fun n => n.2.1.a) P (-(2^70))
def weights (P : List (Q × Q × Q)) (m₀ : ℤ) : List ℕ :=
  forceN (P.map fun n => n.1.a.toNat*(expI (n.2.1.a-m₀)).hi) fun l =>
  seqN (l.foldl (fun s n => s+n) 0) fun s => l.map fun n => n*2^56/s
/-- Centre of the signals. -/
def centre (um : ℤ) (P : List (Q × Q × Q)) : Q :=
  let c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2
  ⟨um,c.b,0,c.w,0,0⟩
/-- Bound of the displacement of node `N` of cell `i`, for speeds within their radii, plus `skew`. -/
def travel (i : ℕ) (N : Node) : ℕ :=
  ((N.p+1).toNat*T.reach i+(N.q+1).toNat*T.reach (i+1))/2^56+1+T.skew
/-- Signal of the displaced node, relative to `U`. -/
def site (G : Geo) (i : ℕ) (U : Q) (N : Node) : Q :=
  ((T.axis S (T.n+1) (T.travel i N)).add (T.axis S T.n T.skew)).force fun m => S.tidy ((G.sig S N m).sub U)
def siteMax (G : Geo) (i : ℕ) (U : Q) : ℕ := maxN (fun N => (T.site S G i U N).mag) T.nodes 0
def cell (MS : ℕ) (G : Geo) (i : ℕ) (P : List (Q × Q × Q)) : Cell :=
  seqZ (midZ P) fun um => seqZ (topZ P) fun m₀ => forceN (weights P m₀) fun ws =>
  (centre um P).force fun U => seqN (T.siteMax S G i U) fun bz => mkCell S MS um m₀ ws bz P

def loNode : Node := ⟨-(2^56),2^56,0,0⟩
def hiNode : Node := ⟨2^56,0,2^56,0⟩
end Table
def Geo.knot (S : Shape) (G : Geo) (N : Node) : Knot :=
  (G.mix S N).force fun m => (S.tidy (S.logW (G.pos S N m))).force fun x =>
  (G.sig S N m).force fun s => ⟨x,s,x.a+x.dev⟩

/-! ### Comparison with a stored panel -/
def sameZ (a b : ℤ) : Bool := decide (a = b)
def Cell.same (A B : Cell) : Bool :=
  A.U.same B.U && A.tau.same B.tau && sameL A.mu B.mu && Nat.beq A.b B.b && Nat.beq A.bz B.bz &&
    Nat.beq A.w0 B.w0 && sameZ A.lx B.lx
def Knot.same (A B : Knot) : Bool := A.L.same B.L && A.u.same B.u && sameZ A.lx B.lx

namespace Table
variable (T : Table)
/-- Exponent that compares the stored mass with the largest logarithm. -/
def excess (C : Cell) : ℕ := C.b*C.b/2^57+1+(C.tau.a+C.tau.dev-C.lx).toNat
def boundOK (C : Cell) : Bool :=
  Nat.ble C.U.mag (46*ONE) && Nat.ble C.bz (6*ONE) && Nat.ble (C.w0*expU (excess C)) (2^117)
/-- Test of one cell of the stored panel `P`. -/
def cellOK (P : Panel) (i : ℕ) : Bool :=
  forceL (T.chebs P.S) fun Ts => T.geoK P.S Ts i fun G =>
    P.S.invOK G.gap &&
    ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (G.knot P.S loNode).same (P.lo.getD i ⟨zeroQ,zeroQ,0⟩) &&
    (G.knot P.S hiNode).same (P.hi.getD i ⟨zeroQ,zeroQ,0⟩) &&
    Nat.ble (P.lo.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    Nat.ble (P.hi.getD i ⟨zeroQ,zeroQ,0⟩).u.mag (46*ONE) &&
    boundOK (cellAt P i) &&
    forceP (G.nodes P.S T.nodes) fun p =>
      (p.all fun n => Nat.ble n.2.2.mag (46*ONE)) && (T.cell P.S P.MS G i p).same (cellAt P i)

/-- Linear form in the axes. -/
def lin (S : Shape) (f : ℕ → ℤ) : Q := sumQ (fun j => T.axis S j (f j)) (T.n+2)
def level (i j : ℕ) : ℤ := (T.V.getD i []).getD j 0
def stepsOK (S : Shape) : ℕ → List (ℤ × Q) → Bool
  | _,[] => true
  | i,s::l => (T.lin S fun j => T.level (i+1) j-T.level i j).same s.2 && stepsOK S (i+1) l
/-- Tests of the remaining entries. -/
def diffOK (P : Panel) : Bool :=
  (List.range (T.m+1)).all fun i => (List.range (T.m+1)).all fun j => (List.range T.n).all fun c =>
    let d := T.liftOf j c-T.liftOf i c
    sameZ (((P.diff.getD i []).getD j []).getD c 0) (d*2^60/2^T.lexp) && Nat.ble d.natAbs (3*2^T.lexp)
def headOK (P : Panel) : Bool :=
  Nat.beq P.S.s 56 && Nat.beq P.U T.n && Nat.beq P.cells.length (T.m+1) && Nat.ble (T.m+1) 14 &&
    Nat.ble 1 P.MT && (T.cuts.all fun l => Nat.ble l.length T.deg) &&
    (T.cells.all fun p => p.all fun l => Nat.ble l.length T.deg) &&
    ((List.range T.n).all fun c => Nat.beq (cutAt P c) (T.sel.getD c 0) && Nat.blt (cutAt P c) T.m) &&
    T.diffOK P && (T.lin P.S (T.level 0)).same P.base && T.stepsOK P.S 0 P.steps
end Table

theorem Q.same_eq {A B : Q} (h : A.same B = true) : A = B := by
  simp only [Q.same,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at h
  obtain ⟨a,b,c,w,z,r⟩ := A
  obtain ⟨a',b',c',w',z',r'⟩ := B
  simp only at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
theorem sameL_eq : ∀ {A B : List Q}, sameL A B = true → A = B
  | [],[],_ => rfl
  | a::l,b::m,h => by
    simp only [sameL,Bool.and_eq_true] at h
    rw [Q.same_eq h.1,sameL_eq h.2]
  | [],_::_,h => by simp [sameL] at h
  | _::_,[],h => by simp [sameL] at h
theorem sameZ_eq {a b : ℤ} (h : sameZ a b = true) : a = b := of_decide_eq_true h
theorem Cell.same_eq {A B : Cell} (h : A.same B = true) : A = B := by
  simp only [Cell.same,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  obtain ⟨U,t,mu,b,bz,w,lx⟩ := A
  obtain ⟨U',t',mu',b',bz',w',lx'⟩ := B
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [Q.same_eq h₁,Q.same_eq h₂,sameL_eq h₃,h₄,h₅,h₆,sameZ_eq h₇]
theorem Knot.same_eq {A B : Knot} (h : A.same B = true) : A = B := by
  simp only [Knot.same,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨L,u,lx⟩ := A
  obtain ⟨L',u',lx'⟩ := B
  simp only at h₁ h₂ h₃
  rw [Q.same_eq h₁,Q.same_eq h₂,sameZ_eq h₃]
end W19
end
end

/- Source module: E19ProdDefs -/
@[expose] public section

/-! Integer tests for the four side conditions of the final box test, all computed from the table of a
window: site masses at any time, distance of the offset from a cut, slope of the profiles at the cuts,
row weights. Only definitions. -/
namespace W19
set_option autoImplicit false

/-- The interval of a pack, without its polynomial. -/
def Q.flat (A : Q) : Q := ⟨A.a,0,0,0,0,A.dev⟩
/-- `W` is an interval that contains the interval of `A`. -/
def Q.inside (A W : Q) : Bool :=
  decide (W.b = 0) && decide (W.c = 0) && Nat.ble ((A.a-W.a).natAbs+A.dev) W.r

/-- `∑ c_q T'_q(v)`: `A`, `B` are `T_q`, `T_{q+1}` and `D`, `E` their derivatives. -/
def Shape.slope (S : Shape) (v : Q) : List Q → Q → Q → Q → Q → Q → Q
  | [],_,_,_,_,o => o
  | c::l,A,B,D,E,o => A.force fun A => B.force fun B => D.force fun D => E.force fun E =>
      (o.add (S.mul c D)).force fun o =>
      S.slope v l B (S.tidy (((S.mul v B).times 2).sub A)) E (S.tidy (((B.add (S.mul v E)).times 2).sub D)) o

/-- Slope of the profile at the node `N` displaced by `m`. -/
def Geo.slope (S : Shape) (G : Geo) (N : Node) (m : Q) : Q :=
  (G.arg S N m).force fun v => (S.mul (S.slope v G.coef unitQ v zeroQ unitQ zeroQ) G.ginv).times 2
/-- At most `0.06`. -/
def slopeTest (A : Q) : Bool := A.force fun A => Nat.ble (100*A.mag) (6*ONE)
/-- Logarithm of the prior at the node. -/
def Geo.logN (S : Shape) (G : Geo) (N : Node) : Q := (G.mix S N).force fun m => S.tidy (S.logW (G.pos S N m))
/-- Node mass times `exp(-ci)`, without the normal constant; `x` is the pack of the logarithm. -/
def Geo.massAt (S : Shape) (G : Geo) (N : Node) (x : Q) (ci : ℤ) : Q :=
  S.mul (G.weight S N) (S.gexp (x.sub ⟨ci*2^56,0,0,0,0,0⟩))
def Geo.mass (S : Shape) (G : Geo) (N : Node) (ci : ℤ) : Q := G.massAt S N (G.logN S N) ci
/-- The nearest integer of `a/2^56`, kept between `-64` and `64`. -/
def ciOf (a : ℤ) : ℤ := seqZ ((2*a+2^56)/2^57) fun c =>
  bif decide (c ≤ -64) then -64 else bif decide (64 ≤ c) then 64 else c
/-- The mass `m`, with deviation `d`, both at scale `2^B`, contains the normal constant times `exp(ci)` times
every nonnegative number in the interval of `A`. -/
def massFit (B : ℕ) (A : Q) (ci m d : ℤ) : Bool :=
  decide (0 ≤ m) &&
    decide ((m-d)*2^178 ≤ (unitN-1)*(((A.a-A.dev).toNat:ℕ):ℤ)*((expI (ci*2^56)).lo:ℤ)*2^B) &&
    decide ((unitN+1)*(A.a+A.dev)*((expI (ci*2^56)).hi:ℤ)*2^B ≤ (m+d)*2^178)
/-- The stored masses `m k`, `d k` of the nodes `k`, `k+1`, ... are right. -/
def Geo.massTest (S : Shape) (G : Geo) (B : ℕ) (m d : ℕ → ℤ) : ℕ → List Node → Bool
  | _,[] => true
  | k,N::l => ((G.logN S N).force fun x => seqZ (ciOf x.a) fun c =>
      (G.massAt S N x c).force fun A => massFit B A c (m k) (d k)) && G.massTest S B m d (k+1) l

/-- `wlo/2^36 ≤ exp(-x^2/50)/(5 sqrt(2 pi))/(lam/D) ≤ whi/2^36` for every `x` in the interval of `A`,
with `D = 2^132*5^12`. -/
def weightTest (A : Q) (lam wlo whi : ℕ) : Bool :=
  seqN A.a.natAbs fun n => seqN A.dev fun d =>
  seqN ((n+d)*(n+d)/(50*2^56)+1) fun e₁ => seqN ((n-d)*(n-d)/(50*2^56)) fun e₀ =>
  Nat.ble e₁ (2^62) && Nat.blt 0 lam &&
    decide ((wlo:ℤ)*lam*(5*2^86) ≤ (unitN-1)*((expI (-(e₁:ℤ))).lo:ℤ)*(2^132*5^12)) &&
    decide ((unitN+1)*((expI (-(e₀:ℤ))).hi:ℤ)*(2^132*5^12) ≤ (whi:ℤ)*lam*(5*2^86))

namespace Table
variable (T : Table) (P : Panel)
/-- Pack of the displaced left end of cell `k+1`. -/
def placeS (S : Shape) (Ts : List Q) (k : ℕ) : Q := (S.curve Ts (nums (T.cutOf (k+1)))).add (T.vel S (k+1))
/-- Pack of the offset minus that end. -/
def restS (S : Shape) (Ts : List Q) (k : ℕ) : Q :=
  ((T.axis S T.n T.wide).add ⟨T.mid,0,0,0,0,1⟩).sub (T.placeS S Ts k)
def placeQ (k : ℕ) : Q := T.placeS P.S (T.chebs P.S) k
def restQ (k : ℕ) : Q := T.restS P.S (T.chebs P.S) k
/-- Pack of the mass of site `(i,k)` times `exp(-ci)`, at the marks of the time of the site. -/
def massQ (i k : ℕ) (ci : ℤ) : Q :=
  (T.geo P.S (T.chebs P.S) i).mass P.S (T.nodes.getD k ⟨0,0,0,0⟩) ci

/-- **Test of cell `i`**: the stored site masses (scale `2^B`) and the slope at the interior ends of the cell. -/
def sideOK (B i : ℕ) (m d : ℕ → ℤ) : Bool :=
  forceL (T.chebs P.S) fun Ts => T.geoK P.S Ts i fun G =>
    P.S.invOK G.gap && ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (Nat.beq i 0 || slopeTest (G.slope P.S loNode G.d0)) &&
    (Nat.beq i T.m || slopeTest (G.slope P.S hiNode G.d1)) && G.massTest P.S B m d 0 T.nodes
/-- **Test of the cuts**: the bounds of the row weight of every column. -/
def cutsOK (lam wlo whi : ℕ → ℕ) : Bool :=
  forceL (T.chebs P.S) fun Ts => (List.range T.n).all fun c =>
    (T.placeS P.S Ts (T.sel.getD c 0)).force fun A => weightTest A (lam c) (wlo c) (whi c)
end Table
end W19
end
