/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoBridge
public import WitsBenchmark.V14GeoConvex_M

public import WitsBenchmark.V14GeoSharp
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.V14GeoWindows


/- Source module: V14GeoSplit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def Split (T : ℝ → ℝ) (a : ℝ) :=
    ∀ x ≤ a, T x-a ≤ -5.59 ∨ -0.52 ≤ T x-a

theorem split (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hb : Center (R (p.fit T)) b) (ha : Center (R (p.fit T)) a)
    (hm : NearPair (R (p.fit T)) b a) : Split T a := by
  obtain ⟨h1,h2,h3,h4⟩ := hm
  obtain ⟨_,c,_,hcb,hca,⟨u,hu,v,hv,_,ho⟩,_,_,hr⟩ :=
    switch_of_gap_bounds ht hb h1 ha h2 h3.le h4.le
  have hw := (Remote.canonical_policy ht).opt
  rw [hk] at hw
  have hc := (ho u).mpr (Or.inl rfl)
  have h5 := on_both_sides ht hb h1 hc hu
    (by rw [abs_le];constructor <;> linarith [hcb.1,hcb.2] : |c-b| ≤ 4.15)
  have h6 := h5.2.2.1
  rw [(physical_branch ht hu hc).1] at h6
  have h7 : u-a ≤ -5.59 := by linarith [le_abs_self (u-b)]
  have h8 (x) (hx : x ∈ Icc c a) (hi : T x ∈ basin (R (p.fit T)) a) : -0.52 ≤ T x-a := by
    have h9 := (on_both_sides ht ha h2 (hw x) hi
      (by rw [abs_le];constructor <;> linarith [hx.1,hx.2,hca.2])).2.2.1
    rw [(physical_branch ht hi (hw x)).1] at h9
    linarith only [h9,neg_le_abs (T x-a)]
  intro x hx
  rcases lt_trichotomy x c with he|he|he
  · exact Or.inl (by linarith only [ordered (by norm_num) he (hw x) hc,h7])
  · subst x
    rcases (ho (T c)).mp (hw c) with h|h
    · exact Or.inl (by rw [h];exact h7)
    exact Or.inr (h8 c ⟨le_rfl,hx⟩ (by rwa [h]))
  exact Or.inr (h8 x ⟨he.le,hx⟩ ((hr x ⟨he,hx⟩).2 (T x) (hw x)))

theorem deficit_mono (hy : 1.5 ≤ y) :
    AntitoneOn (fun t => t * bell (y+t)) (Ici (5.59:ℝ)) := by
  have hd (x : ℝ) : HasDerivAt (fun t => t * bell (y+t))
      ((1-x*(y+x))*bell (y+x)) x := by
    refine HasDerivAt.congr_deriv (by simpa only [] using! (hasDerivAt_id' x).mul ((bell_diff _).comp x ((hasDerivAt_id' x).const_add y))) (Eq.symm ?_)
    simp only [Function.comp_apply]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro x hx
  have h : 5.59 ≤ x := interior_subset hx
  rw [(hd x).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg _ (phi_pos 0 _).le
  have hh := mul_le_mul h (add_le_add hy h) (by norm_num) (by linarith)
  linarith

theorem remote_deficit (hy : 1.5 ≤ y) (hu : u-a ≤ -5.59 ∨ -0.52 ≤ u-a) :
    (a-0.62-u)*φ u (a+y) ≤ 5.59*bell (y+5.59) := by
  rcases hu with hu|hu
  · have h1 : 5.59 ≤ a-u := by linarith
    have ht := deficit_mono hy (show (5.59:ℝ) ∈ Ici (5.59:ℝ) from le_refl (5.59:ℝ)) h1 h1
    have he : φ u (a+y) = bell (y+(a-u)) := by
      rw [φ,bell,normalize,normalize]
      unfold W
      ring_nf
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (phi_pos 0 _).le) ht
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (phi_pos _ _).le)
    (mul_nonneg (by norm_num) (phi_pos 0 _).le)

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoLowerH -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

theorem near_amount (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Windows T a q) (hy : 1.5 ≤ y) :
    0.005*bell y ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have he := (source_value hp).le.trans (slab_mass hp ha hq.1)
  apply le_trans (mul_le_mul_of_nonneg_right he (show 0 ≤ bell y from (phi_pos 0 y).le))
  apply le_trans _ (setIntegral_le_integral (s := Ioc a (a+q))
    (piece_int ht.1.sig p _ _) (.of_forall fun x => piece_nn T _ _ _))
  have hh (x) (hx : x ∈ Ioc a (a+q)) (hr : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx.1.le,hr⟩
    have h3 := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 from
      ⟨by linarith [hx.1],by linarith [hx.2,hq.2]⟩)
    exact ⟨by linarith,by linarith [h3.1.2]⟩
  simpa only [add_zero] using piece_lower ht.1.sig p measurableSet_Ioc (fun _ h => h.2) hh

theorem loss_cap (ht : T ∈ p.canonical) (hw : Windows T a q) (hs : Split T a)
    (hy : 1.5 ≤ y) :
    (a-0.62)*(∫ x, piece T (a+q) (a+y) x ∂p.source) -
      (∫ x, T x*piece T (a+q) (a+y) x ∂p.source) ≤ 5.59*bell (y+5.59) := by
  have hi := (piece_int ht.1.sig p (a+q) (a+y)).const_mul (a-0.62)
  have hj := weighted_signal ht (a+q) (a+y)
  have hu : (∫ _x, 5.59*bell (y+5.59) ∂p.source) = 5.59*bell (y+5.59) := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← integral_const_mul,← integral_sub hi hj,← hu]
  apply integral_mono_ae (hi.sub hj) (integrable_const _)
  filter_upwards [cutoff_ae p (a+q)] with x hx
  rw [Pi.sub_apply,← sub_mul]
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 5.59) (show 0 ≤ bell (y+5.59) from (phi_pos 0 _).le)
  rcases le_or_gt x a with h1|h1
  · by_cases haz : x ∈ Iic (a+q)
    · rw [piece,indicator_of_mem haz]
      exact remote_deficit hy (hs x h1)
    simpa [piece,haz] using h0
  rcases lt_or_gt_of_ne hx with h2|h2
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [(hw.active x ⟨h1.le,h2⟩).1])
      (piece_nn T _ _ _)) h0
  simpa [piece,show x ∉ Iic (a+q) from not_le.mpr h2] using h0

theorem posterior_lower (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Windows T a q) (hs : Split T a)
    (hy : 1.5 ≤ y) : -0.621 ≤ Packet.H p.source (Iic (a+q)) T (a+y)-a := by
  have h1 := near_amount ht hp ha hq hw hy
  have h2 := loss_cap ht hw hs hy
  have h3 := negligible hy
  rw [le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ ((density_data ht (a+q)).2 (a+y))
  rw [retained_first ht,prefix_integral ht.1.sig,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  linarith only [h1,h2,h3]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoMix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q v₀ : ℝ}

theorem branch_mix (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Windows T a q) (hs : Split T a) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hv : 6.19 ≤ v) (hB : φ (a+v) (a+z) ≤ B) :
    let P := Packet.P p.source (Iic (a+q)) T (a+z)
    let H := Packet.H p.source (Iic (a+q)) T (a+z)
    let U := envelope p A Q y
    let θ := v*B/(U+B)
    let F := harm P (φ (a+v) (a+z))*(a+v-H)^2
    F ≤ (v+0.621)^2*harm U B ∧ (max (2/y) 0.5 ≤ θ → F ≤ v^2*harm U B) := by
  have h2 : Q ∈ Icc (0:ℝ) 4.2 := ⟨by linarith,hQ⟩
  have hu := prefix_bound ht.1.sig hp ha hq h2 hw hy hc
  have hP := (density_data ht (a+q)).2 (a+z)
  have hφ := phi_pos (a+v) (a+z)
  have hl := posterior_lower ht hp h0 ⟨h1,hq.trans hQ⟩ hw hs (hc.trans hy)
  have hT (x) (h : x<a+q) : T x ≤ a+0.72 := by
    rcases le_total x a with hx|hx
    · linarith [hw.prior x hx]
    have hg := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    linarith [(hw.active x ⟨hx,h⟩).2,hg.1.2]
  have hh := kept_upper (source_halves p (a+q)).1 ht.1.sig hT (a+z)
  dsimp only
  constructor
  · rw [show a+v-Packet.H p.source (Iic (a+q)) T (a+z) =
      v-(Packet.H p.source (Iic (a+q)) T (a+z)-a) by ring]
    exact crude_mix hP hφ hu hB hl (by linarith)
  intro h
  have h3 := (le_max_right _ _).trans h
  have h4 := (div_le_iff₀ (by linarith : 0 < y)).mp ((le_max_left _ _).trans h)
  exact sharp_mix hP hφ (hP.trans_le hu) hB rfl (retained_cost ht hp ha hq h2 hw hy hc h3 h4)

theorem displaced_pdf (hd : 0 ≤ d) (hv : d ≤ |z-v|) :
    φ (a+v) (a+z) ≤ bell d := by
  have he : φ (a+v) (a+z) = bell |z-v| := by
    rw [φ,bell,normalize,normalize]
    unfold W
    rw [zero_sub,neg_sq,sq_abs]
    ring_nf
  rw [he]
  exact bell_order hd hv

theorem observation_box (hz : z ∈ Icc y (y+0.01)) :
    φ (a+v) (a+z) ≤ bell (max 0 (max (y-v) (v-(y+0.01)))) := by
  apply displaced_pdf (le_max_left _ _)
  exact max_le (abs_nonneg _) (max_le (by linarith [hz.1,le_abs_self (z-v)])
    (by linarith [hz.2,neg_le_abs (z-v)]))

end Wits.Gaussian.V14.Geo
end
end
