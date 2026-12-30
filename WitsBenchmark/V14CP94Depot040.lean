/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.FareSweep
public import WitsBenchmark.V14CP94Depot039
@[expose] public section

/- V14NewAtlasFenceGrid -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fence
open Tight.Dense
set_option maxHeartbeats 900000000
set_option maxRecDepth 49000
set_option Elab.async false
noncomputable def askF (a i j s : Nat) : Nat := BW.pick (Nat.beq a 7)
    (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ j) 101) (BW.both (Nat.ble (raw% j+81) i) (Nat.ble (Nat.succ s) 8800))) 25
      (BW.pick (BW.both (Nat.ble (raw% j+85) i) (Nat.ble (Nat.succ s) 9000)) 23 0))
  (BW.pick (Nat.beq a 5)
    (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ j) 105) (BW.both (Nat.ble (raw% j+81) i) (Nat.ble (Nat.succ s) 8800))) 23
      (BW.pick (BW.both (Nat.ble (raw% j+85) i) (Nat.ble (Nat.succ s) 9000)) 22 0))
  (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ j) 104) (BW.both (Nat.ble (raw% j+77) i) (Nat.ble (Nat.succ s) 8600))) 23
      (BW.pick (BW.both (Nat.ble (raw% j+81) i) (Nat.ble (Nat.succ s) 8800)) 22 0)))
theorem askF_eq (a i j : ℕ) : askF a i j (50*i-9*(j+1)) = ask a i j := by
  unfold askF ask narrowSpan
  simp only [BW.Tab.pick_if,BW.Tab.orb_iff,BW.both_iff,BW.ble_iff,Nat.succ_le_iff,Nat.beq_eq]

/-- the fast test of a row -/
noncomputable def rowF (a b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.both (BW.both (Nat.ble (Nat.succ w) (raw% 400+10*a)) (Nat.ble 58 (Nat.add i b)))
  (BW.Tab.cv (fun L z n => BW.Tab.lvO (raw% 400+10*a) w L z n) BW.Tab.dT 114 (Nat.add i b) (fun fs => BW.force (intercept a) fun I => BW.all (fun u => BW.force (raw% 93+u) fun j => BW.Tab.imp (Nat.ble (raw% j+76) i) (BW.force (raw% 50*i-9*(j+1)) fun s => BW.Tab.imp (Nat.ble 8401 s) (BW.force (BW.Tab.mn (Nat.succ (askF a i j s)) (raw% (I+399+(j+1)*(j+1)-(i-j)*(i-j))/400)) fun k => BW.Tab.imp (Nat.ble 23 k) (BW.Tab.ht' i j k fs)))) 0 27) ms [])
theorem rowF_ok (a b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF a b w i ms = true) : ∃ xs, PaidAt a b w i xs := by
  unfold rowF at hh; rw [BW.both_iff,BW.both_iff,BW.ble_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  have hl := hw.2; have hw := hw.1
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.d_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃⟩ := BW.Tab.lvO_ok h₁
    exact ⟨hw,h₁,h₃,(score_dsum _ _ hl).symm ▸ h₂⟩
  · intro u
    rw [BW.Debit.fe] at h
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Tab.mn_eq] at h
    intro j h₁ h₂ h₃
    have e := askF_eq a i j
    have h := h h₁ h₂
    have h : 23 ≤ min (askF a i j (50*i-9*(j+1))+1) ((intercept a+399+(j+1)*(j+1)-(i-j)*(i-j))/400) →
      BW.Tab.ht' i j (min (askF a i j (50*i-9*(j+1))+1) ((intercept a+399+(j+1)*(j+1)-(i-j)*(i-j))/400)) _ = true := h
    rw [e] at h
    obtain ⟨t,ht,h₃,h₄⟩ := BW.Tab.ht_ok' (h h₃)
    exact ⟨_,List.mem_map_of_mem ht,h₃,h₄⟩

theorem fast_cov {lo hi : ℕ} (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF a b w) hi L lo = true) : Coverage a b w lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, PaidAt a b w i xs) (rowF_ok a b w) L lo hh i h₁ h₂

theorem bars7_5 : Coverage 7 5 76 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(93,0,21)],[(93,0,24)],[(94,0,27)],[(94,0,30),(106,0,31)],[(95,0,33),(100,0,34)],[(95,0,36),(98,0,37)],[(96,0,39),(99,0,40)],[(96,0,42),(98,0,43),(110,0,44)],[(97,0,47),(99,0,48)],[(97,0,51),(98,0,52),(100,0,53)],[(98,0,56),(99,0,57),(100,0,58),(112,0,59)],[(98,0,61),(100,0,62),(111,0,64)],[(99,0,67),(116,0,70)],[(99,0,72),(110,0,73)],[(100,0,77),(105,0,78)],[(100,0,82),(111,0,83),(115,0,84)],[(116,0,88)],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars7_7 : Coverage 7 7 108 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(93,0,27)],[(93,0,30),(96,0,31)],[(94,0,33),(97,0,34)],[(94,0,36),(96,0,37)],[(95,0,39),(97,0,40)],[(95,0,42),(97,0,43),(99,0,44)],[(96,0,47),(97,0,48),(109,0,49)],[(96,0,51),(97,0,52),(99,0,53),(111,0,54)],[(97,0,56),(98,0,57),(99,0,58),(100,0,59)],[(97,0,61),(98,0,62),(100,0,64)],[(98,0,67),(100,0,68),(105,0,70)],[(98,0,72),(99,0,73),(100,0,74),(111,0,75)],[(99,0,77),(100,0,78),(112,0,79),(116,0,80)],[(99,0,82),(100,0,83),(104,0,84)],[(100,0,87),(105,0,88)],[(100,0,91),(111,0,93)],[(116,0,97)],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars7_10 : Coverage 7 10 146 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(93,0,36)],[(93,0,39),(94,0,40)],[(94,0,42),(95,0,43),(97,0,44)],[(94,0,47),(95,0,48),(97,0,49)],[(95,0,52),(97,0,53),(98,0,54)],[(95,0,57),(96,0,58),(98,0,59)],[(96,0,62),(98,0,63),(99,0,64)],[(96,0,67),(97,0,68),(98,0,69),(99,0,70)],[(97,0,72),(98,0,73),(99,0,74),(100,0,75),(106,0,76)],[(97,0,78),(98,0,79),(100,0,80)],[(98,0,83),(99,0,84),(100,0,85),(105,0,86)],[(98,0,87),(99,0,88),(100,0,89)],[(99,0,92),(100,0,93)],[(99,0,96),(100,0,97)],[(100,0,100)],[(100,0,103)],[(116,0,107)],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars0_5 : Coverage 0 5 76 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(100,0,27)],[(100,0,30)],[(101,0,33)],[(101,0,36)],[(102,0,39)],[(102,0,42),(111,0,43)],[(103,0,47),(116,0,48)],[(103,0,51),(112,0,52)],[(105,0,56),(110,0,57)],[(111,0,61)],[(116,0,67)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars0_7 : Coverage 0 7 108 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(100,0,33)],[(100,0,36)],[(101,0,39),(109,0,40)],[(101,0,42),(102,0,43)],[(102,0,47),(103,0,48)],[(102,0,52)],[(103,0,57),(116,0,58)],[(103,0,61),(113,0,62)],[(105,0,67)],[(111,0,72)],[(116,0,78)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars0_10 : Coverage 0 10 146 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(100,0,42),(101,0,43)],[(100,0,48)],[(101,0,52),(103,0,53)],[(101,0,57),(102,0,58)],[(102,0,62),(106,0,63)],[(102,0,67),(103,0,68),(111,0,69)],[(103,0,73),(116,0,74)],[(103,0,78)],[(105,0,83),(109,0,84)],[(111,0,88)],[(116,0,93)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars5_5 : Coverage 5 5 76 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(98,0,24)],[(99,0,27)],[(99,0,30)],[(100,0,33)],[(100,0,36)],[(101,0,39)],[(101,0,42),(110,0,43)],[(102,0,47),(103,0,48)],[(102,0,51),(103,0,52)],[(103,0,56),(104,0,57),(111,0,58)],[(103,0,61),(104,0,62)],[(104,0,67),(116,0,68)],[(104,0,72)],[(105,0,77)],[(111,0,82),(112,0,83)],[(116,0,87)],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars5_7 : Coverage 5 7 108 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(98,0,30)],[(99,0,33)],[(99,0,36)],[(100,0,39)],[(100,0,42),(101,0,43)],[(101,0,47),(102,0,48)],[(101,0,52)],[(102,0,57),(103,0,58)],[(102,0,61),(103,0,62)],[(103,0,67),(104,0,68)],[(103,0,72),(104,0,73)],[(104,0,77),(112,0,78),(116,0,79)],[(104,0,83)],[(105,0,87)],[(111,0,92)],[(116,0,96)],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
theorem bars5_10 : Coverage 5 10 146 169 212 :=
  fast_cov [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(98,0,39)],[(99,0,42),(100,0,43)],[(99,0,48)],[(100,0,52),(103,0,53)],[(100,0,57),(101,0,58)],[(101,0,62),(106,0,63)],[(101,0,67),(102,0,68),(111,0,69)],[(102,0,72),(103,0,74)],[(102,0,78),(103,0,79)],[(103,0,83),(104,0,84),(113,0,85)],[(103,0,88),(111,0,89)],[(104,0,92),(105,0,93)],[(104,0,97)],[(105,0,100)],[(111,0,103)],[(116,0,106)],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fence
end

/- V14NewAtlasBond -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fence
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Rapid.FareGrid.After
set_option maxHeartbeats 45000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b a A d D f F J M z : ℕ}

theorem table (hz : z=0 ∨ z=5 ∨ z=7) (hs : s < 22)
    (hb : b ∈ bands s) : Coverage z b (width b) 169 212 := by
  simp only [bands,if_pos (show s < 40 by omega),List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hz with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · exact bars0_5
  · exact bars0_7
  · exact bars0_10
  · exact bars5_5
  · exact bars5_7
  · exact bars5_10
  · exact bars7_5
  · exact bars7_7
  · exact bars7_10

theorem lower (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k)
    (hw : Frame s i j k) (hs : s < 22) (hz : z=0 ∨ z=5 ∨ z=7) (ha : z ≤ s) (hc : intercept s ≤ intercept z) :
    ask z i j < k ∨ 120 ≤ j ∨ 212 < i := by
  by_cases hj : 120 ≤ j
  · exact Or.inr (Or.inl hj)
  by_cases hi : 212 < i
  · exact Or.inr (Or.inr hi)
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hw' : 0 < (width b:ℝ)/40 := by unfold width;split_ifs <;> norm_num
  exact Or.inl (charge hp ha hc le_rfl hw' rfl hw (above hp hg hn) (by omega) (by omega)
    (table hz hs hg.2.1) hh)

def start (a A F : ℕ) : ℕ :=
  if 7 ≤ a ∧ F ≤ 25 then 101 else if 5 ≤ a ∧ A < 7 ∧ F ≤ 23 then 105
  else if A < 5 ∧ F ≤ 23 then 104 else 93

def due (a A F d : ℕ) : ℕ :=
  if 7 ≤ a ∧ F ≤ 23 ∧ 85 ≤ d then 9000
  else if 7 ≤ a ∧ F ≤ 25 ∧ 81 ≤ d then 8800
  else if 5 ≤ a ∧ A < 7 ∧ F ≤ 22 ∧ 85 ≤ d then 9000
  else if 5 ≤ a ∧ A < 7 ∧ F ≤ 23 ∧ 81 ≤ d then 8800
  else if A < 5 ∧ F ≤ 22 ∧ 81 ≤ d then 8800
  else if A < 5 ∧ F ≤ 23 ∧ 77 ≤ d then 8600 else 8401

theorem paid (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k)
    (hw : Frame s i j k) (ha : a ≤ s) (hA : s ≤ A) (hu : A ≤ 21)
    (hd : d ≤ i-j) (hF : k ≤ F) :
    start a A F ≤ j ∧ due a A F d ≤ exactGap i j := by
  have hk := above hp hg hn
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hj := hw.lo
  have he := Gain.Second.Risk27.offset_le hh.gate (by have := hw.left;omega) hk
  have hl := hw.ample
  have h₀ : 0 ≤ s := Nat.zero_le _
  have hs : s < 22 := by omega
  have hl' : 8401 ≤ exactGap i j := hl
  have aux : ∀ z, (z=0 ∨ z=5 ∨ z=7) → z ≤ s → intercept s ≤ intercept z →
      ask z i j < k ∨ 120 ≤ j ∨ 212 < i := fun z hz hz' => lower hp hg hn hw hs hz hz'
  have bar₇ (h : 7 ≤ a) :
      (F ≤ 25 → 101 ≤ j ∧ (81 ≤ d → 8800 ≤ exactGap i j)) ∧
      (F ≤ 23 → 85 ≤ d → 9000 ≤ exactGap i j) := by
    have hr := aux 7 (by simp) (h.trans ha) (by unfold intercept;split_ifs <;> omega)
    have h₁ : (if j<101 ∨ (j+81 ≤ i ∧ narrowSpan i j < 8800) then 25
        else if j+85 ≤ i ∧ narrowSpan i j < 9000 then 23 else 0) < k ∨
        120 ≤ j ∨ 212 < i := by simpa [ask,if_pos (rfl : (7:ℕ)=7),Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply] using hr
    unfold narrowSpan at h₁
    unfold exactGap
    clear hr
    split_ifs at h₁ ⊢ <;> omega
  have bar₅ (h : 5 ≤ a) (h' : A < 7) :
      (F ≤ 23 → 105 ≤ j ∧ (81 ≤ d → 8800 ≤ exactGap i j)) ∧
      (F ≤ 22 → 85 ≤ d → 9000 ≤ exactGap i j) := by
    have hr := aux 5 (by simp) (h.trans ha) (by unfold intercept;split_ifs <;> omega)
    have h₁ : (if j<105 ∨ (j+81 ≤ i ∧ narrowSpan i j < 8800) then 23
        else if j+85 ≤ i ∧ narrowSpan i j < 9000 then 22 else 0) < k ∨
        120 ≤ j ∨ 212 < i := by simpa only [ask,if_neg (by decide : ¬(5:ℕ)=7),if_pos (rfl : (5:ℕ)=5)] using! hr
    unfold narrowSpan at h₁
    unfold exactGap
    clear hr
    split_ifs at h₁ ⊢ <;> omega
  have bar₀ (h : A < 5) :
      (F ≤ 23 → 104 ≤ j ∧ (77 ≤ d → 8600 ≤ exactGap i j)) ∧
      (F ≤ 22 → 81 ≤ d → 8800 ≤ exactGap i j) := by
    have hr := aux 0 (by simp) h₀ (by unfold intercept;split_ifs <;> omega)
    have h₁ : (if j<104 ∨ (j+77 ≤ i ∧ narrowSpan i j < 8600) then 23
        else if j+81 ≤ i ∧ narrowSpan i j < 8800 then 22 else 0) < k ∨
        120 ≤ j ∨ 212 < i := by
      simpa only [ask,if_neg (by decide : ¬(0:ℕ)=7),if_neg (by decide : ¬(0:ℕ)=5)] using hr
    unfold narrowSpan at h₁
    unfold exactGap
    clear hr
    split_ifs at h₁ ⊢ <;> omega
  constructor
  · unfold start
    split_ifs with h h' h''
    · exact ((bar₇ h.1).1 h.2).1
    · exact ((bar₅ h'.1 h'.2.1).1 h'.2.2).1
    · exact ((bar₀ h''.1).1 h''.2).1
    exact hj
  unfold due
  split_ifs with u v w x y t
  · exact (bar₇ u.1).2 u.2.1 u.2.2
  · exact ((bar₇ v.1).1 v.2.1).2 v.2.2
  · exact (bar₅ w.1 w.2.1).2 w.2.2.1 w.2.2.2
  · exact ((bar₅ x.1 x.2.1).1 x.2.2.1).2 x.2.2.2
  · exact (bar₀ y.1).2 y.2.1 y.2.2
  · exact ((bar₀ t.1).1 t.2.1).2 t.2.2
  exact hl'

theorem use_block_bound (h : Clear (10000+250*a+25*J) (10000+250*A+25*217) d D f F M)
    (hJ : A ≤ 21 ∧ (J ≤ start a A F ∨ intercept A + J*J ≤ 400*f+d*d))
    (hM : M ≤ due a A F d ∨ (M+9 ≤ 50*d+41*J ∧ M+10 ≤ 50*d+40*max 120 J)) :
    Block a A d D f F := by
  intro p s b i j k hp hg hn hw hs hS hd hD hf hF
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  obtain ⟨hv,hm⟩ := paid hp hg hn hw hs hS hJ.1 hd hF
  have hj : J ≤ j := hJ.2.elim (fun h => h.trans hv)
    (fun h => at_least hw hS hd hf (Or.inr h))
  have hl := hw.left
  have hu := hw.hi
  have hG : M ≤ exactGap i j := by
    rcases hM with hM|⟨hM,hN⟩
    · exact hM.trans hm
    unfold exactGap
    split <;> omega
  exact h hp (by omega) (by have := hw.right;omega) hG
    (by unfold Gain.Rapid.radius;omega) (by unfold Gain.Rapid.radius;omega) hd hD hf hF hh

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fence
end
end

/- V14NewAtlasDiscount -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
open Parameters Local Local.Low TableBound Trace Packet Central Saving Calc
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {d i j k n c : ℕ} {x V r u v : ℝ}
variable {U : ℕ} {b : Plan} {xs ys : Strip}


def Discount (b : Plan) (xs ys : Strip) : Prop :=
  ∀ i : Fin 321, value xs i.val ≤ value ys i.val ∨
    2*i.val ≤ b.L ∧ 8700*i.val*i.val ≤ value ys i.val

instance (b : Plan) (xs ys : Strip) : Decidable (Discount b xs ys) := by
  unfold Discount
  infer_instance

theorem cap_discount (h : Paid b U xs) (ht : Tail b xs) (hz : Discount b xs ys)
    (hi : i ≤ 320) (hv : V ≤ (b.K:ℝ)/100) (hd : b.L ≤ d) :
    savedCeil true V ((d:ℝ)/40) (book b U) i ≤ wing ys (Saving.knot i)/10^9 := by
  have h₀ := hz ⟨i,by omega⟩
  dsimp only [Fin.val_mk] at h₀
  rcases h₀ with he|⟨hl,he⟩
  · apply (cap_after h ht hi hv hd).trans
    rw [at_knot,at_knot]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by norm_num)
  have hl' : 2*(i:ℝ) ≤ d := by exact_mod_cast (hl.trans hd)
  have hk : Saving.knot i ≤ (d:ℝ)/40 := by unfold Saving.knot;linarith only [hl']
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast at he'
  rw [at_knot]
  unfold savedCeil
  dsimp only
  rw [if_pos (And.intro rfl hk)]
  apply le_trans (min_le_right _ _)
  unfold Saving.knot
  linarith only [he']

theorem hats_discount (hp : p.σ=5) (h : Paid b U xs) (ht : Tail b xs) (hz : Discount b xs ys) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (r : ℝ) (hi : i ≤ 320) :
    Saving.hats p r (savedCeil true V ((d:ℝ)/40) (book b U)) i +
      (∫ x in Ioi (r+Saving.knot i), envelope ys (x-r) ∂p.source) ≤
        ∫ x in Ioi r, envelope ys (x-r) ∂p.source := by
  induction i with
  | zero => simp [Saving.hats,Saving.knot]
  | succ i ih =>
    have hh := total_int p r ys
    have hl := Second.rise i
    have hu := ih (by omega)
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V ((d:ℝ)/40) (book b U) i)
      (savedCeil true V ((d:ℝ)/40) (book b U) (i+1)) hl.le
    rw [Saving.split_tail hh (show r+Saving.knot i ≤ r+Saving.knot (i+1) by linarith only [hl])] at hu
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hu
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    apply le_trans (interpolate (by linarith only [hx.1]) (by linarith only [hx.2])
      (cap_discount h ht hz (by omega) hv hd) (cap_discount h ht hz hi hv hd))
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

theorem average_discount (hp : p.σ=5) (h : Paid b U xs) (ht : Tail b xs) (hz : Discount b xs ys) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (hK : b.K ≤ 27) (r : ℝ) :
    Saving.Aupper p r V (savedCeil true V ((d:ℝ)/40) (book b U)) ≤
      (∫ x in Ioi r, wing ys (x-r) ∂p.source)/tail p r/10^9+0.7*rightEffort p r 12 := by
  have hh := hats_discount hp h ht hz hd hv r (le_refl 320)
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope ys (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (total_int p r ys).integrableOn measurableSet_Ioi
    intro x hx
    have hk : (b.K:ℝ) ≤ 27 := by exact_mod_cast hK
    exact tail_point ys (by linarith only [hv,hk])
      (by linarith only [mem_Ioi.mp hx])
  apply (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans_eq
  unfold envelope
  rw [integral_add ((integrable p r ys).div_const _).integrableOn
      ((right_integrable p r 12).const_mul _).integrableOn,
    integral_div,integral_const_mul,add_div,mul_div_assoc (0.7:ℝ),
    Second.Risk27.effort hp r (by norm_num : (0:ℝ) ≤ 12)]
  ring

theorem payment_discount (hp : p.σ=5) (h : Paid b U xs) (ht : Tail b xs) (hz : Discount b xs ys) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (hK : b.K ≤ 27) (hi : 0 < i) (hr : pt i ≤ r) :
    Saving.Aupper p r V (savedCeil true V ((d:ℝ)/40) (book b U)) ≤
      (tab i ys:ℝ)/10^20 := by
  have h₁ := (wing_order hp hr ys).trans (total_le hp hi ys)
  have he : pt i + 12 = pt (i+12000) := by unfold pt;push_cast;ring
  have h₂ := (Rapid.price_order hp hr (by norm_num : (0:ℝ) ≤ 12) le_rfl).trans
    ((Calc.charge_upper hp hi (Nat.le_add_right i 12000) he).trans (rounded _))
  apply (average_discount hp h ht hz hd hv hK r).trans
  unfold tab
  push_cast
  linarith only [h₁,h₂]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
end
end

/- V14NewAtlasDiscountRegion -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid.After
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs ys : Fare.Strip}
variable {m L β ξ c y w : ℝ}


open Gain.Fare.After
private theorem p94_760_pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)


theorem reject_discount (hp : p.σ=5) (hb : Gain.Fare.After.Paid b (D+1) xs) (htail : Tail b xs) (hz : Discount b xs ys) (hbK : b.K ≤ 27) (hq : Good q) (h : Region ys q K r R D)
    (hg : 200*q.m ≤ exactGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨_,hi',_,_,hj',_⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    rw [←gap_equal hi' hj']
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 := by
    have hkk : (k:ℝ) ≤ 26 := by exact_mod_cast (show k ≤ 26 by omega)
    unfold floorV
    intro _
    linarith only [hkk]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij') (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub hij']
    ring
  have he : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hs := hn.saving hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (admissible (b:=b) hlo hpr hbK (Nat.add_le_add_right hhi 1))).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hvk : ((k:ℝ)+1)/100 ≤ (b.K:ℝ)/100 := by
    have hi' : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
    exact div_le_div_of_nonneg_right hi' (by norm_num)
  have hav := payment_discount hp hb htail hz hlo hvk hbK hr₀ (p94_760_pt_mono hr₁)
  rw [he] at hav hlim
  have hu := mean_order hp (p94_760_pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := p94_760_pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar ht]



variable {d f F M t : ℕ}
theorem cover_discount (hb : Gain.Fare.After.Paid b (D+1) xs) (ht : Tail b xs) (hz : Discount b xs ys) (hq : Good q)
    (h : Region ys q f r R D) (hn : 200*q.m ≤ M ∧ b.L ≤ d ∧ F ≤ q.k ∧ F < b.K ∧ b.K ≤ 27) :
    Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hm ha hR hd hD hf hF
  obtain ⟨he,hl,hk,hk',hK⟩ := hn
  exact reject_discount hp hb ht hz hK hq h (he.trans hm) hj hi ha hR (hl.trans hd) hD hf
    (hF.trans hk) (hF.trans_lt hk')

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid.After
end
end

/- V14NewAtlasHitGoldT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT0V0 : Plan := ⟨76,23⟩
def hatGoldT0V0 : Strip := [(0,236865),
   (10,226030),
   (20,17105),
   (40,412350),
   (50,399999),
   (60,382521),
   (70,6212026),
   (80,3124929),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT0V0 : Gain.Fare.After.Paid planGoldT0V0 (77+1) hatGoldT0V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT0V0 : Tail planGoldT0V0 hatGoldT0V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT0V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,416245),
   (50,8611),
   (52,362895),
   (56,1),
   (58,1),
   (60,382521),
   (66,1),
   (70,6212026),
   (80,3124930),
   (90,7985680),
   (100,602496),
   (110,542859),
   (120,663047),
   (130,869035),
   (140,1081914),
   (150,1327036),
   (160,2356112),
   (180,3975800),
   (200,3608401),
   (220,4375800),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000001)]
theorem checkDiscountGoldT0V0 : Gain.Fare.After.Discount planGoldT0V0 hatGoldT0V0 tipGoldT0V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT0V1 : Plan := ⟨78,23⟩
def hatGoldT0V1 : Strip := [(0,236691),
   (10,272120),
   (20,23527),
   (30,27662),
   (40,327611),
   (50,425201),
   (60,376371),
   (70,5137596),
   (80,3225235),
   (90,8802319),
   (100,744650),
   (110,467876),
   (120,679046),
   (130,809035),
   (140,1064200),
   (150,1384462),
   (160,2236398),
   (180,3992800),
   (200,3574400),
   (220,4392800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT0V1 : Gain.Fare.After.Paid planGoldT0V1 (83+1) hatGoldT0V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT0V1 : Tail planGoldT0V1 hatGoldT0V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT0V1 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,263515),
   (30,275783),
   (54,303716),
   (58,1),
   (60,376371),
   (62,1),
   (66,1),
   (70,5137596),
   (80,3225235),
   (90,8802320),
   (100,744650),
   (110,467877),
   (120,679047),
   (130,809035),
   (140,1064201),
   (150,1384462),
   (160,2236399),
   (180,3992800),
   (200,3574400),
   (220,4392801),
   (240,4000000),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT0V1 : Gain.Fare.After.Discount planGoldT0V1 hatGoldT0V1 tipGoldT0V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT0V2 : Plan := ⟨84,23⟩
def hatGoldT0V2 : Strip := [(0,236169),
   (10,299892),
   (20,23939),
   (30,21370),
   (40,182629),
   (50,466350),
   (60,366358),
   (70,2896863),
   (80,4066430),
   (90,8643825),
   (100,2225680),
   (110,432055),
   (120,681644),
   (130,732119),
   (140,975091),
   (150,1439931),
   (160,1983455),
   (180,3966200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT0V2 : Gain.Fare.After.Paid planGoldT0V2 (89+1) hatGoldT0V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT0V2 : Tail planGoldT0V2 hatGoldT0V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT0V2 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,541400),
   (60,485451),
   (62,65257),
   (70,2896864),
   (80,4066431),
   (90,8643825),
   (100,2225680),
   (110,432056),
   (120,681644),
   (130,732119),
   (140,975091),
   (150,1439932),
   (160,1983455),
   (180,3966201),
   (200,3560000),
   (220,4400001),
   (240,4000000),
   (260,4000001),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT0V2 : Gain.Fare.After.Discount planGoldT0V2 hatGoldT0V2 tipGoldT0V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT0V3 : Plan := ⟨90,23⟩
def hatGoldT0V3 : Strip := [(0,235646),
   (10,299792),
   (20,24562),
   (40,73076),
   (50,520150),
   (60,360795),
   (70,736797),
   (80,6309182),
   (90,5547825),
   (100,5105680),
   (110,444055),
   (120,681738),
   (130,755931),
   (140,810972),
   (150,1350202),
   (160,1939475),
   (180,3844122),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT0V3 : Gain.Fare.After.Paid planGoldT0V3 (92+1) hatGoldT0V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT0V3 : Tail planGoldT0V3 hatGoldT0V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT0V3 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,480142),
   (60,111573),
   (62,348108),
   (70,736798),
   (80,6309183),
   (90,5547825),
   (100,5105681),
   (110,444056),
   (120,681738),
   (130,755932),
   (140,810972),
   (150,1350202),
   (160,1939476),
   (180,3844122),
   (200,3560000),
   (220,4400002),
   (240,4000001),
   (260,4000000),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT0V3 : Gain.Fare.After.Discount planGoldT0V3 hatGoldT0V3 tipGoldT0V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT1V0 : Plan := ⟨93,23⟩
def hatGoldT1V0 : Strip := [(0,235385),
   (10,284270),
   (20,40345),
   (40,8000),
   (50,521232),
   (60,369040),
   (70,367909),
   (80,6081319),
   (90,4652325),
   (100,6545680),
   (110,494495),
   (120,656859),
   (130,684369),
   (140,868389),
   (150,1183830),
   (160,1982401),
   (180,3764152),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT1V0 : Gain.Fare.After.Paid planGoldT1V0 (93+1) hatGoldT1V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT1V0 : Tail planGoldT1V0 hatGoldT1V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT1V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,72350),
   (36,387642),
   (62,424082),
   (70,367910),
   (80,6081320),
   (90,4652325),
   (100,6545681),
   (110,494495),
   (120,656859),
   (130,684370),
   (140,868389),
   (150,1183830),
   (160,1982402),
   (180,3764152),
   (200,3560049),
   (220,4399952),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT1V0 : Gain.Fare.After.Discount planGoldT1V0 hatGoldT1V0 tipGoldT1V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT1V1 : Plan := ⟨94,23⟩
def hatGoldT1V1 : Strip := [(0,235298),
   (10,299724),
   (20,24978),
   (30,11120),
   (40,29280),
   (50,486268),
   (60,383725),
   (70,365090),
   (80,5568358),
   (90,4639984),
   (100,7025680),
   (110,530495),
   (120,618859),
   (130,663729),
   (140,895669),
   (150,1132655),
   (160,1993003),
   (180,3736085),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT1V1 : Gain.Fare.After.Paid planGoldT1V1 (95+1) hatGoldT1V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT1V1 : Tail planGoldT1V1 hatGoldT1V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT1V1 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,302106),
   (38,160914),
   (62,398375),
   (70,365091),
   (80,5568358),
   (90,4639984),
   (100,7025681),
   (110,530496),
   (120,618860),
   (130,663729),
   (140,895669),
   (150,1132656),
   (160,1993003),
   (180,3736085),
   (200,3560001),
   (220,4400000),
   (240,4000001),
   (260,4000000),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT1V1 : Gain.Fare.After.Discount planGoldT1V1 hatGoldT1V1 tipGoldT1V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT1V2 : Plan := ⟨96,23⟩
def hatGoldT1V2 : Strip := [(0,235124),
   (10,299690),
   (20,33808),
   (30,31378),
   (50,419136),
   (60,413053),
   (70,361656),
   (80,4868650),
   (90,4349330),
   (100,7985680),
   (110,602495),
   (120,542859),
   (130,663046),
   (140,869035),
   (150,1081913),
   (160,2005092),
   (180,3678055),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT1V2 : Gain.Fare.After.Paid planGoldT1V2 (97+1) hatGoldT1V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT1V2 : Tail planGoldT1V2 hatGoldT1V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT1V2 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,88825),
   (38,403517),
   (64,330848),
   (70,361657),
   (80,4868650),
   (90,4349331),
   (100,7985681),
   (110,602495),
   (120,542860),
   (130,663047),
   (140,869036),
   (150,1081913),
   (160,2005092),
   (180,3678056),
   (200,3559999),
   (220,4400002),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT1V2 : Gain.Fare.After.Discount planGoldT1V2 hatGoldT1V2 tipGoldT1V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT1V3 : Plan := ⟨98,23⟩
def hatGoldT1V3 : Strip := [(0,234950),
   (10,299655),
   (20,25680),
   (30,39715),
   (50,355123),
   (60,440405),
   (70,359545),
   (80,4203588),
   (90,4093353),
   (100,8802319),
   (110,744650),
   (120,467876),
   (130,679046),
   (140,809035),
   (150,1064200),
   (160,2002661),
   (180,3618199),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT1V3 : Gain.Fare.After.Paid planGoldT1V3 (98+1) hatGoldT1V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT1V3 : Tail planGoldT1V3 hatGoldT1V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT1V3 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,319236),
   (40,117918),
   (64,314576),
   (70,359546),
   (80,4203588),
   (90,4093354),
   (100,8802320),
   (110,744650),
   (120,467877),
   (130,679047),
   (140,809035),
   (150,1064201),
   (160,2002661),
   (180,3618200),
   (200,3560000),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT1V3 : Gain.Fare.After.Discount planGoldT1V3 hatGoldT1V3 tipGoldT1V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT2V0 : Plan := ⟨99,23⟩
def hatGoldT2V0 : Strip := [(0,234863),
   (10,322121),
   (20,57329),
   (30,25687),
   (50,312490),
   (60,453523),
   (70,355552),
   (80,3600432),
   (90,4284268),
   (100,9080679),
   (110,853177),
   (120,451439),
   (130,681644),
   (140,781736),
   (150,1061183),
   (160,1996387),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT2V0 : Gain.Fare.After.Paid planGoldT2V0 (102+1) hatGoldT2V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT2V0 : Tail planGoldT2V0 hatGoldT2V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT2V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,448834),
   (38,64728),
   (66,283452),
   (70,355553),
   (80,3600432),
   (90,4284269),
   (100,9080679),
   (110,853178),
   (120,451439),
   (130,681645),
   (140,781736),
   (150,1061184),
   (160,1996388),
   (180,3587490),
   (200,3560050),
   (220,4399951),
   (240,4000000),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT2V0 : Gain.Fare.After.Discount planGoldT2V0 hatGoldT2V0 tipGoldT2V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT2V1 : Plan := ⟨103,23⟩
def hatGoldT2V1 : Strip := [(0,234515),
   (10,321863),
   (20,43622),
   (30,35107),
   (40,4893),
   (50,212373),
   (60,514829),
   (70,351670),
   (80,2140906),
   (90,4700222),
   (100,9165209),
   (110,1734912),
   (120,435439),
   (130,681644),
   (140,730369),
   (150,1003682),
   (160,1959372),
   (180,3469373),
   (200,3621600),
   (220,4276850),
   (240,4061550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT2V1 : Gain.Fare.After.Paid planGoldT2V1 (104+1) hatGoldT2V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT2V1 : Tail planGoldT2V1 hatGoldT2V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT2V1 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,426839),
   (40,67751),
   (70,580483),
   (80,2140906),
   (90,4700223),
   (100,9165209),
   (110,1734913),
   (120,435440),
   (130,681644),
   (140,730370),
   (150,1003682),
   (160,1959373),
   (180,3469373),
   (200,3621600),
   (220,4276851),
   (240,4061550),
   (260,4000000),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT2V1 : Gain.Fare.After.Discount planGoldT2V1 hatGoldT2V1 tipGoldT2V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT2V2 : Plan := ⟨76,23⟩
def hatGoldT2V2 : Strip := [(0,236865),
   (10,239765),
   (20,24275),
   (30,19095),
   (40,399392),
   (50,403068),
   (60,380279),
   (70,6024495),
   (80,3284591),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT2V2 : Gain.Fare.After.Paid planGoldT2V2 (79+1) hatGoldT2V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT2V2 : Tail planGoldT2V2 hatGoldT2V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT2V2 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,253740),
   (30,227141),
   (52,371780),
   (56,1),
   (60,380280),
   (62,1),
   (70,6024495),
   (80,3284592),
   (90,7985680),
   (100,602495),
   (110,542860),
   (120,663047),
   (130,869035),
   (140,1081913),
   (150,1327037),
   (160,2356111),
   (180,3975801),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT2V2 : Gain.Fare.After.Discount planGoldT2V2 hatGoldT2V2 tipGoldT2V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT2V3 : Plan := ⟨80,23⟩
def hatGoldT2V3 : Strip := [(0,236517),
   (10,239998),
   (20,3485),
   (30,4008),
   (40,319362),
   (50,443560),
   (60,376642),
   (70,4727741),
   (80,2923331),
   (90,9301921),
   (100,973556),
   (110,447439),
   (120,681644),
   (130,756953),
   (140,1059368),
   (150,1428875),
   (160,2117400),
   (180,3998000),
   (200,3560400),
   (220,4399800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT2V3 : Gain.Fare.After.Paid planGoldT2V3 (80+1) hatGoldT2V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT2V3 : Tail planGoldT2V3 hatGoldT2V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT2V3 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,137960),
   (32,297291),
   (54,307080),
   (58,1),
   (60,376642),
   (62,1),
   (70,4727742),
   (80,2923332),
   (90,9301921),
   (100,973556),
   (110,447440),
   (120,681644),
   (130,756954),
   (140,1059368),
   (150,1428876),
   (160,2117400),
   (180,3998001),
   (200,3560400),
   (220,4399800),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT2V3 : Gain.Fare.After.Discount planGoldT2V3 hatGoldT2V3 tipGoldT2V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT3Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT3V0 : Plan := ⟨81,23⟩
def hatGoldT3V0 : Strip := [(0,236430),
   (10,323280),
   (20,40290),
   (40,236717),
   (50,448291),
   (60,367957),
   (70,3852430),
   (80,3455249),
   (90,9407921),
   (100,1151556),
   (110,443439),
   (120,681644),
   (130,738369),
   (140,1048910),
   (150,1447543),
   (160,2065974),
   (180,3994000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT3V0 : Gain.Fare.After.Paid planGoldT3V0 (89+1) hatGoldT3V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT3V0 : Tail planGoldT3V0 hatGoldT3V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT3V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,605379),
   (60,553861),
   (62,23927),
   (70,3852431),
   (80,3455250),
   (90,9407921),
   (100,1151557),
   (110,443439),
   (120,681644),
   (130,738370),
   (140,1048910),
   (150,1447544),
   (160,2065975),
   (180,3994000),
   (200,3560050),
   (220,4399951),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000001)]
theorem checkDiscountGoldT3V0 : Gain.Fare.After.Discount planGoldT3V0 hatGoldT3V0 tipGoldT3V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT3V1 : Plan := ⟨90,23⟩
def hatGoldT3V1 : Strip := [(0,235646),
   (10,323668),
   (20,80686),
   (40,39600),
   (50,504003),
   (60,356002),
   (70,424852),
   (80,6595543),
   (90,5547825),
   (100,5105680),
   (110,444055),
   (120,681738),
   (130,755931),
   (140,810972),
   (150,1350202),
   (160,1939475),
   (180,3844122),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT3V1 : Gain.Fare.After.Paid planGoldT3V1 (97+1) hatGoldT3V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT3V1 : Tail planGoldT3V1 hatGoldT3V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT3V1 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,515517),
   (34,95798),
   (64,388892),
   (70,424853),
   (80,6595543),
   (90,5547826),
   (100,5105680),
   (110,444056),
   (120,681738),
   (130,755932),
   (140,810972),
   (150,1350203),
   (160,1939475),
   (180,3844122),
   (200,3560000),
   (220,4400001),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000001)]
theorem checkDiscountGoldT3V1 : Gain.Fare.After.Discount planGoldT3V1 hatGoldT3V1 tipGoldT3V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT3V2 : Plan := ⟨98,23⟩
def hatGoldT3V2 : Strip := [(0,234950),
   (10,326260),
   (20,78790),
   (50,342490),
   (60,441523),
   (70,355552),
   (80,3912432),
   (90,4360017),
   (100,8802319),
   (110,744650),
   (120,467876),
   (130,679046),
   (140,809035),
   (150,1064200),
   (160,2002661),
   (180,3618199),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT3V2 : Gain.Fare.After.Paid planGoldT3V2 (102+1) hatGoldT3V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT3V2 : Tail planGoldT3V2 hatGoldT3V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT3V2 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,114692),
   (38,479561),
   (70,576314),
   (80,3912432),
   (90,4360018),
   (100,8802319),
   (110,744651),
   (120,467877),
   (130,679046),
   (140,809036),
   (150,1064200),
   (160,2002661),
   (180,3618200),
   (200,3560000),
   (220,4400001),
   (240,4000000),
   (260,4000001),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT3V2 : Gain.Fare.After.Discount planGoldT3V2 hatGoldT3V2 tipGoldT3V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT3V3 : Plan := ⟨103,23⟩
def hatGoldT3V3 : Strip := [(0,234515),
   (10,321863),
   (20,43622),
   (30,35107),
   (40,4893),
   (50,212373),
   (60,514829),
   (70,351670),
   (80,2140906),
   (90,4700222),
   (100,9165209),
   (110,1734912),
   (120,435439),
   (130,681644),
   (140,730369),
   (150,1003682),
   (160,1959372),
   (180,3469373),
   (200,3621600),
   (220,4276850),
   (240,4061550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT3V3 : Gain.Fare.After.Paid planGoldT3V3 (104+1) hatGoldT3V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT3V3 : Tail planGoldT3V3 hatGoldT3V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT3V3 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,426839),
   (40,67751),
   (70,580483),
   (80,2140906),
   (90,4700223),
   (100,9165209),
   (110,1734913),
   (120,435440),
   (130,681644),
   (140,730370),
   (150,1003682),
   (160,1959373),
   (180,3469373),
   (200,3621600),
   (220,4276851),
   (240,4061550),
   (260,4000000),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT3V3 : Gain.Fare.After.Discount planGoldT3V3 hatGoldT3V3 tipGoldT3V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT4Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT4V0 : Plan := ⟨76,23⟩
def hatGoldT4V0 : Strip := [(0,139957),
   (5,193815),
   (10,139489),
   (15,6739),
   (20,1810),
   (25,38190),
   (40,276157),
   (45,246469),
   (50,186598),
   (55,186473),
   (60,189794),
   (65,194495),
   (70,5094482),
   (75,1665532),
   (85,4903650),
   (90,5416350),
   (95,235011),
   (100,484989),
   (110,387119),
   (115,311480),
   (120,353210),
   (125,308191),
   (130,510647),
   (135,408586),
   (140,502361),
   (145,750518),
   (150,836466),
   (155,230622),
   (160,2240800),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT4V0 : Gain.Fare.After.Paid planGoldT4V0 (79+1) hatGoldT4V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT4V0 : Tail planGoldT4V0 hatGoldT4V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT4V0 : Strip := [(0,17401),
   (2,34800),
   (4,26101),
   (5,17400),
   (6,26101),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,26100),
   (15,17400),
   (16,26101),
   (18,34800),
   (20,34800),
   (22,34801),
   (24,26101),
   (25,17400),
   (26,26101),
   (28,318290),
   (30,148246),
   (52,292889),
   (55,186473),
   (56,1),
   (58,1),
   (60,189795),
   (64,1),
   (65,194495),
   (66,1),
   (70,5094483),
   (75,1665532),
   (85,4903651),
   (90,5416350),
   (95,235012),
   (100,484989),
   (110,387119),
   (115,311481),
   (120,353210),
   (125,308191),
   (130,510648),
   (135,408587),
   (140,502361),
   (145,750519),
   (150,836466),
   (155,230623),
   (160,2240801),
   (180,3975800),
   (200,3608401),
   (220,4375800),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT4V0 : Gain.Fare.After.Discount planGoldT4V0 hatGoldT4V0 tipGoldT4V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT4V1 : Plan := ⟨80,23⟩
def hatGoldT4V1 : Strip := [(0,139869),
   (5,193295),
   (10,139866),
   (15,6970),
   (35,8017),
   (40,150835),
   (45,329035),
   (50,186454),
   (55,185178),
   (60,187840),
   (65,192426),
   (70,2422841),
   (75,4417374),
   (85,1429289),
   (90,8237072),
   (95,700407),
   (100,573475),
   (105,99757),
   (110,115119),
   (115,564881),
   (120,118597),
   (125,561214),
   (130,270836),
   (135,411020),
   (140,529067),
   (145,649582),
   (150,872174),
   (155,463820),
   (160,1885490),
   (180,3998000),
   (200,3560400),
   (220,4399800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT4V1 : Gain.Fare.After.Paid planGoldT4V1 (80+1) hatGoldT4V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT4V1 : Tail planGoldT4V1 hatGoldT4V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT4V1 : Strip := [(0,17401),
   (2,34800),
   (4,26101),
   (5,17400),
   (6,26101),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,26100),
   (15,17400),
   (16,26101),
   (18,34800),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34800),
   (30,126955),
   (32,292462),
   (54,230326),
   (55,185178),
   (56,1),
   (60,187841),
   (64,1),
   (65,192426),
   (66,1),
   (70,2422841),
   (75,4417375),
   (85,1429289),
   (90,8237073),
   (95,700407),
   (100,573475),
   (105,99758),
   (110,115119),
   (115,564881),
   (120,118597),
   (125,561215),
   (130,270836),
   (135,411021),
   (140,529068),
   (145,649582),
   (150,872174),
   (155,463821),
   (160,1885491),
   (180,3998000),
   (200,3560401),
   (220,4399800),
   (240,4000000),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT4V1 : Gain.Fare.After.Discount planGoldT4V1 hatGoldT4V1 tipGoldT4V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT4V2 : Plan := ⟨81,23⟩
def hatGoldT4V2 : Strip := [(0,139848),
   (5,193163),
   (10,186410),
   (15,80579),
   (40,60520),
   (45,352393),
   (50,181811),
   (55,180569),
   (60,184153),
   (65,187038),
   (70,704305),
   (75,6109211),
   (85,801289),
   (90,8461072),
   (95,1092407),
   (100,525475),
   (105,159757),
   (110,47119),
   (115,632881),
   (120,58599),
   (125,613210),
   (130,218838),
   (135,425853),
   (140,546233),
   (145,579499),
   (150,894583),
   (155,526422),
   (160,1802763),
   (180,3994000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT4V2 : Gain.Fare.After.Paid planGoldT4V2 (89+1) hatGoldT4V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT4V2 : Tail planGoldT4V2 hatGoldT4V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT4V2 : Strip := [(0,17401),
   (2,34800),
   (4,26101),
   (5,17400),
   (6,26101),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,26100),
   (15,17400),
   (16,26101),
   (18,34800),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,591825),
   (58,192932),
   (60,304891),
   (64,1),
   (65,187038),
   (66,1),
   (70,704306),
   (75,6109211),
   (85,801290),
   (90,8461072),
   (95,1092408),
   (100,525475),
   (105,159758),
   (110,47120),
   (115,632881),
   (120,58599),
   (125,613211),
   (130,218839),
   (135,425853),
   (140,546234),
   (145,579500),
   (150,894583),
   (155,526423),
   (160,1802763),
   (180,3994000),
   (200,3560050),
   (220,4399951),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000001)]
theorem checkDiscountGoldT4V2 : Gain.Fare.After.Discount planGoldT4V2 hatGoldT4V2 tipGoldT4V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT4V3 : Plan := ⟨90,23⟩
def hatGoldT4V3 : Strip := [(0,139652),
   (5,191988),
   (10,185055),
   (15,120104),
   (20,3201),
   (40,34894),
   (45,69106),
   (50,350246),
   (55,177715),
   (60,175639),
   (65,181032),
   (70,180376),
   (75,220314),
   (80,6530678),
   (90,1429289),
   (95,8237072),
   (100,700407),
   (105,573475),
   (110,99757),
   (115,115119),
   (120,564881),
   (125,118597),
   (130,561214),
   (135,270836),
   (140,411020),
   (145,529067),
   (150,649582),
   (155,872174),
   (160,1503388),
   (180,3844122),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT4V3 : Gain.Fare.After.Paid planGoldT4V3 (98+1) hatGoldT4V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT4V3 : Tail planGoldT4V3 hatGoldT4V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT4V3 : Strip := [(0,17401),
   (2,34800),
   (4,26101),
   (5,17400),
   (6,26101),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,26100),
   (15,17400),
   (16,26101),
   (18,34800),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34800),
   (30,34801),
   (32,613001),
   (64,149435),
   (65,326798),
   (70,180376),
   (75,220315),
   (80,6530678),
   (90,1429289),
   (95,8237073),
   (100,700407),
   (105,573476),
   (110,99757),
   (115,115120),
   (120,564881),
   (125,118597),
   (130,561214),
   (135,270837),
   (140,411021),
   (145,529067),
   (150,649583),
   (155,872174),
   (160,1503389),
   (180,3844122),
   (200,3560001),
   (220,4400000),
   (240,4000001),
   (260,4000000),
   (280,4000001),
   (300,4000001)]
theorem checkDiscountGoldT4V3 : Gain.Fare.After.Discount planGoldT4V3 hatGoldT4V3 tipGoldT4V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT5Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT5V0 : Plan := ⟨99,23⟩
def hatGoldT5V0 : Strip := [(0,139456),
   (5,190814),
   (10,183697),
   (15,121847),
   (20,4186),
   (50,132173),
   (55,372482),
   (60,173347),
   (65,173812),
   (70,178865),
   (75,177515),
   (80,223231),
   (85,6488575),
   (95,2172530),
   (100,7782590),
   (105,423648),
   (110,621475),
   (115,39757),
   (120,183119),
   (125,496881),
   (130,186408),
   (135,493592),
   (140,330647),
   (145,408586),
   (150,513338),
   (155,687105),
   (160,1652834),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT5V0 : Gain.Fare.After.Paid planGoldT5V0 (103+1) hatGoldT5V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT5V0 : Tail planGoldT5V0 hatGoldT5V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT5V0 : Strip := [(0,17401),
   (2,34800),
   (4,26101),
   (5,17400),
   (6,26101),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,26100),
   (15,17400),
   (16,26101),
   (18,34800),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34800),
   (30,34801),
   (32,34800),
   (34,34800),
   (36,312202),
   (38,260460),
   (70,489018),
   (75,177516),
   (80,223231),
   (85,6488576),
   (95,2172530),
   (100,7782590),
   (105,423649),
   (110,621476),
   (115,39757),
   (120,183119),
   (125,496882),
   (130,186409),
   (135,493592),
   (140,330648),
   (145,408586),
   (150,513338),
   (155,687106),
   (160,1652834),
   (180,3587491),
   (200,3560049),
   (220,4399952),
   (240,4000000),
   (260,4000001),
   (280,4000000),
   (300,4000000)]
theorem checkDiscountGoldT5V0 : Gain.Fare.After.Discount planGoldT5V0 hatGoldT5V0 tipGoldT5V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT5V1 : Plan := ⟨104,23⟩
def hatGoldT5V1 : Strip := [(0,139347),
   (5,190161),
   (10,182945),
   (15,87547),
   (35,10692),
   (40,29308),
   (55,369486),
   (60,254407),
   (65,173437),
   (70,173987),
   (75,179551),
   (80,178711),
   (85,3112397),
   (90,3478024),
   (100,6967650),
   (105,3352350),
   (110,379011),
   (115,340989),
   (125,523119),
   (130,191480),
   (135,457210),
   (140,221557),
   (145,563915),
   (150,441952),
   (155,502361),
   (160,1697379),
   (180,3441027),
   (200,3663800),
   (220,4192400),
   (240,4103800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT5V1 : Gain.Fare.After.Paid planGoldT5V1 (104+1) hatGoldT5V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT5V1 : Tail planGoldT5V1 hatGoldT5V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT5V1 : Strip := [(0,17401),
   (2,34800),
   (4,26101),
   (5,17400),
   (6,26101),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,26100),
   (15,17400),
   (16,26101),
   (18,34800),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34800),
   (30,34801),
   (32,34800),
   (34,26100),
   (35,17401),
   (36,26100),
   (38,34801),
   (40,84665),
   (42,403415),
   (70,444638),
   (75,179552),
   (80,178712),
   (85,3112397),
   (90,3478025),
   (100,6967651),
   (105,3352351),
   (110,379011),
   (115,340990),
   (125,523119),
   (130,191481),
   (135,457210),
   (140,221558),
   (145,563916),
   (150,441952),
   (155,502362),
   (160,1697379),
   (180,3441027),
   (200,3663801),
   (220,4192400),
   (240,4103800),
   (260,4000001),
   (280,4000000),
   (300,4000000)]
theorem checkDiscountGoldT5V1 : Gain.Fare.After.Discount planGoldT5V1 hatGoldT5V1 tipGoldT5V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT5V2 : Plan := ⟨105,23⟩
def hatGoldT5V2 : Strip := [(0,234341),
   (10,321734),
   (20,43925),
   (30,26224),
   (40,13776),
   (50,158717),
   (60,533122),
   (70,349515),
   (80,1462321),
   (90,5416325),
   (100,8127825),
   (110,2705680),
   (120,434055),
   (130,681644),
   (140,736119),
   (150,945091),
   (160,1937759),
   (180,3411827),
   (200,3703600),
   (220,4112849),
   (240,4143551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT5V2 : Gain.Fare.After.Paid planGoldT5V2 (105+1) hatGoldT5V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT5V2 : Tail planGoldT5V2 hatGoldT5V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT5V2 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,326008),
   (40,142511),
   (70,569036),
   (80,1462321),
   (90,5416326),
   (100,8127826),
   (110,2705680),
   (120,434056),
   (130,681644),
   (140,736120),
   (150,945092),
   (160,1937759),
   (180,3411828),
   (200,3703601),
   (220,4112849),
   (240,4143552),
   (260,4000000),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT5V2 : Gain.Fare.After.Discount planGoldT5V2 hatGoldT5V2 tipGoldT5V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT5V3 : Plan := ⟨106,23⟩
def hatGoldT5V3 : Strip := [(0,234254),
   (10,339193),
   (20,68452),
   (30,38101),
   (50,122852),
   (60,542697),
   (70,344252),
   (80,848622),
   (90,6021577),
   (100,7611825),
   (110,3185680),
   (120,436055),
   (130,681644),
   (140,740119),
   (150,915091),
   (160,1929559),
   (180,3380027),
   (200,3740800),
   (220,4038399),
   (240,4180801),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT5V3 : Gain.Fare.After.Paid planGoldT5V3 (109+1) hatGoldT5V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT5V3 : Tail planGoldT5V3 hatGoldT5V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT5V3 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,563358),
   (70,287972),
   (80,1008495),
   (90,6021578),
   (100,7611826),
   (110,3185680),
   (120,436056),
   (130,681644),
   (140,740119),
   (150,915092),
   (160,1929559),
   (180,3380028),
   (200,3740800),
   (220,4038400),
   (240,4180802),
   (260,4000000),
   (280,4000001),
   (300,4000001)]
theorem checkDiscountGoldT5V3 : Gain.Fare.After.Discount planGoldT5V3 hatGoldT5V3 tipGoldT5V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT6Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT6V0 : Plan := ⟨110,23⟩
def hatGoldT6V0 : Strip := [(0,233906),
   (10,359184),
   (20,126910),
   (40,8764),
   (50,50836),
   (60,555101),
   (70,341935),
   (80,343736),
   (90,5214784),
   (100,6872669),
   (110,5105680),
   (120,444055),
   (130,681738),
   (140,755931),
   (150,810972),
   (160,1897878),
   (180,3235921),
   (200,3864800),
   (220,3790400),
   (240,4304800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT6V0 : Gain.Fare.After.Paid planGoldT6V0 (116+1) hatGoldT6V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT6V0 : Tail planGoldT6V0 hatGoldT6V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT6V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,34800),
   (42,664343),
   (70,16595),
   (80,626035),
   (90,5214785),
   (100,6872669),
   (110,5105681),
   (120,444056),
   (130,681738),
   (140,755931),
   (150,810973),
   (160,1897878),
   (180,3235922),
   (200,3864800),
   (220,3790401),
   (240,4304800),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT6V0 : Gain.Fare.After.Discount planGoldT6V0 hatGoldT6V0 tipGoldT6V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT6V1 : Plan := ⟨117,23⟩
def hatGoldT6V1 : Strip := [(0,233341),
   (10,359848),
   (20,204441),
   (30,2370),
   (40,6800),
   (50,33200),
   (60,326818),
   (70,446953),
   (80,329883),
   (90,2321368),
   (100,6230803),
   (110,8465680),
   (120,638495),
   (130,504859),
   (140,671046),
   (150,839035),
   (160,1749631),
   (180,2975429),
   (200,3985600),
   (220,3548850),
   (240,4425550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT6V1 : Gain.Fare.After.Paid planGoldT6V1 (126+1) hatGoldT6V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT6V1 : Tail planGoldT6V1 hatGoldT6V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT6V1 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,34800),
   (42,729118),
   (80,336439),
   (90,2486067),
   (100,6230803),
   (110,8465681),
   (120,638495),
   (130,504860),
   (140,671046),
   (150,839036),
   (160,1749631),
   (180,2975430),
   (200,3985601),
   (220,3548850),
   (240,4425551),
   (260,4000001),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGoldT6V1 : Gain.Fare.After.Discount planGoldT6V1 hatGoldT6V1 tipGoldT6V1 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT6V2 : Plan := ⟨127,23⟩
def hatGoldT6V2 : Strip := [(0,232706),
   (10,356058),
   (20,266315),
   (30,24921),
   (40,18891),
   (50,21109),
   (60,44000),
   (70,581009),
   (80,314252),
   (90,319439),
   (100,4259115),
   (110,9218010),
   (120,3665680),
   (130,438055),
   (140,681644),
   (150,744119),
   (160,1590057),
   (180,2648620),
   (200,3916000),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT6V2 : Gain.Fare.After.Paid planGoldT6V2 (138+1) hatGoldT6V2 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT6V2 : Tail planGoldT6V2 hatGoldT6V2 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT6V2 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,34800),
   (42,34800),
   (44,34801),
   (46,839289),
   (90,321130),
   (100,4494397),
   (110,9218011),
   (120,3665680),
   (130,438056),
   (140,681644),
   (150,744120),
   (160,1590057),
   (180,2648621),
   (200,3916000),
   (220,3520049),
   (240,4439951),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT6V2 : Gain.Fare.After.Discount planGoldT6V2 hatGoldT6V2 tipGoldT6V2 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT6V3 : Plan := ⟨139,23⟩
def hatGoldT6V3 : Strip := [(0,231944),
   (10,351509),
   (20,302900),
   (30,73647),
   (40,20810),
   (50,19190),
   (70,242827),
   (80,518300),
   (90,300273),
   (100,308047),
   (110,6447682),
   (120,9909815),
   (130,853177),
   (140,451439),
   (150,681644),
   (160,1312328),
   (180,2526977),
   (200,3587491),
   (220,3520050),
   (240,4439950),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT6V3 : Gain.Fare.After.Paid planGoldT6V3 (151+1) hatGoldT6V3 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT6V3 : Tail planGoldT6V3 hatGoldT6V3 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT6V3 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,34800),
   (42,34800),
   (44,34801),
   (46,34801),
   (48,34800),
   (50,34801),
   (52,940423),
   (100,123513),
   (110,6865795),
   (120,9909816),
   (130,853177),
   (140,451440),
   (150,681644),
   (160,1312329),
   (180,2526977),
   (200,3587492),
   (220,3520050),
   (240,4439951),
   (260,4000001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT6V3 : Gain.Fare.After.Discount planGoldT6V3 hatGoldT6V3 tipGoldT6V3 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitGoldT7Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGoldT7V0 : Plan := ⟨152,23⟩
def hatGoldT7V0 : Strip := [(0,231119),
   (10,346843),
   (20,310555),
   (30,243530),
   (40,27953),
   (60,38115),
   (70,1885),
   (80,402066),
   (90,411357),
   (100,280235),
   (110,286658),
   (120,9728511),
   (130,6832678),
   (140,458495),
   (150,694859),
   (160,1125564),
   (180,2247948),
   (200,3171629),
   (220,3911800),
   (240,3656399),
   (260,4391801),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT7V0 : Gain.Fare.After.Paid planGoldT7V0 (171+1) hatGoldT7V0 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT7V0 : Tail planGoldT7V0 hatGoldT7V0 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT7V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,34800),
   (42,34800),
   (44,34801),
   (46,34801),
   (48,34800),
   (50,34801),
   (52,34800),
   (54,34800),
   (56,1166543),
   (120,9903513),
   (130,7114450),
   (140,458496),
   (150,694859),
   (160,1125565),
   (180,2247949),
   (200,3171629),
   (220,3911801),
   (240,3656399),
   (260,4391801),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT7V0 : Gain.Fare.After.Discount planGoldT7V0 hatGoldT7V0 tipGoldT7V0 := Gain.Fare.After.disc_ok (by decide +kernel)
def planGoldT7V1 : Plan := ⟨172,23⟩
def hatGoldT7V1 : Strip := [(0,229850),
   (10,340851),
   (20,300446),
   (30,263963),
   (40,64890),
   (50,35752),
   (60,4248),
   (90,439508),
   (100,455421),
   (110,263419),
   (120,268341),
   (130,7877327),
   (140,8597489),
   (150,458495),
   (160,1048044),
   (180,1811656),
   (200,2588779),
   (220,3791521),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGoldT7V1 : Gain.Fare.After.Paid planGoldT7V1 (187+1) hatGoldT7V1 := Gain.Fare.After.sweep_ok (by decide +kernel)
theorem checkTailGoldT7V1 : Tail planGoldT7V1 hatGoldT7V1 := Gain.Fare.After.last_ok (by decide +kernel)
def tipGoldT7V1 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,34801),
   (38,34801),
   (40,34800),
   (42,34800),
   (44,34801),
   (46,34801),
   (48,34800),
   (50,34801),
   (52,34800),
   (54,34800),
   (56,34801),
   (58,34800),
   (60,34801),
   (62,34801),
   (64,34800),
   (66,1155115),
   (130,7679085),
   (140,9176307),
   (150,458495),
   (160,1048044),
   (180,1811657),
   (200,2588779),
   (220,3791522),
   (240,3480001),
   (260,4480001),
   (280,4000000),
   (300,4000001)]
theorem checkDiscountGoldT7V1 : Gain.Fare.After.Discount planGoldT7V1 hatGoldT7V1 tipGoldT7V1 := Gain.Fare.After.disc_ok (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
