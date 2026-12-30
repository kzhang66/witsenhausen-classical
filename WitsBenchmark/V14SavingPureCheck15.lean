/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingPureAssess




/- Source module: V14SavingPureCheck00_M -/
@[expose] public section

/-! ### V14SavingPureCheck00 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through256 : ∀ i < 256, Sound i := more (k:=256) through0 (by decide +kernel)
theorem through512 : ∀ i < 512, Sound i := more (k:=256) through256 (by decide +kernel)
theorem through768 : ∀ i < 768, Sound i := more (k:=256) through512 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/-! ### V14SavingPureCheckKnown -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def feeMap (n : Nat) : Nat :=
  let j := n/210
  let bits : Nat := (if j < 1 then 0x6363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363632d2c2b2a6363636363636363292827262524236363636363632221201f1e1d1c1b1a6363196363636363636363636363636363636318171615141363636363636363631211100f0e0d0c0b6363630a6363636363636363636363636363636309080763636363636363636363630605040302636363636363636363636363636363636363636363636363636363636363636363636363636301006363636363636363 else 0x636363636363636363636363636363636363636363636363636363636363636363636363636363494847636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363634663636363636363636363636345444363636363636363636363634241403f3e63636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363633d3c3b636363636363636363633a39383736636363636363633534333231302f2e63)
  (bits >>> (8*(n%210))) % 256

def registered (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => (53,22,26)
  | 1 => (53,22,27)
  | 2 => (54,22,24)
  | 3 => (54,22,25)
  | 4 => (54,22,26)
  | 5 => (54,22,27)
  | 6 => (54,22,28)
  | 7 => (54,23,26)
  | 8 => (54,23,27)
  | 9 => (54,23,28)
  | 10 => (54,24,31)
  | 11 => (55,22,21)
  | 12 => (55,22,22)
  | 13 => (55,22,23)
  | 14 => (55,22,24)
  | 15 => (55,22,25)
  | 16 => (55,22,26)
  | 17 => (55,22,27)
  | 18 => (55,22,28)
  | 19 => (55,23,23)
  | 20 => (55,23,24)
  | 21 => (55,23,25)
  | 22 => (55,23,26)
  | 23 => (55,23,27)
  | 24 => (55,23,28)
  | 25 => (55,24,31)
  | 26 => (56,22,20)
  | 27 => (56,22,21)
  | 28 => (56,22,22)
  | 29 => (56,22,23)
  | 30 => (56,22,24)
  | 31 => (56,22,25)
  | 32 => (56,22,26)
  | 33 => (56,22,27)
  | 34 => (56,22,28)
  | 35 => (56,23,21)
  | 36 => (56,23,22)
  | 37 => (56,23,23)
  | 38 => (56,23,24)
  | 39 => (56,23,25)
  | 40 => (56,23,26)
  | 41 => (56,23,27)
  | 42 => (56,24,22)
  | 43 => (56,24,23)
  | 44 => (56,24,24)
  | 45 => (56,24,25)
  | 46 => (58,22,19)
  | 47 => (58,22,20)
  | 48 => (58,22,21)
  | 49 => (58,22,22)
  | 50 => (58,22,23)
  | 51 => (58,22,24)
  | 52 => (58,22,25)
  | 53 => (58,22,26)
  | 54 => (58,23,20)
  | 55 => (58,23,21)
  | 56 => (58,23,22)
  | 57 => (58,23,23)
  | 58 => (58,23,24)
  | 59 => (58,24,21)
  | 60 => (58,24,22)
  | 61 => (58,24,23)
  | 62 => (60,22,18)
  | 63 => (60,22,19)
  | 64 => (60,22,20)
  | 65 => (60,22,21)
  | 66 => (60,22,22)
  | 67 => (60,23,20)
  | 68 => (60,23,21)
  | 69 => (60,23,22)
  | 70 => (60,24,21)
  | 71 => (62,22,18)
  | 72 => (62,22,19)
  | 73 => (62,22,20)

  | _ => (0,0,0)

def atRow (n : Nat) : Nat :=
  feeMap (((gap (row n)-53)*3+(V (row n)-22))*14+(choice n-18))

def known (n : Nat) : Bool :=
  decide (atRow n < 74 ∧ registered (atRow n) = (gap (row n), V (row n),choice n))

theorem start_known : ∀ i < 0, known i = true := by omega
theorem known_add {m n : Nat} (h : ∀ i < m, known i = true)
    (t : inspectAll (fun i => known (m+i)) n = true) :
    ∀ i < m+n, known i = true := by
  intro i hi
  by_cases h₀ : i < m
  · exact h i h₀
  have ht := inspect_spec _ t (show i-m < n by omega)
  rwa [Nat.add_sub_of_le (Nat.le_of_not_lt h₀)] at ht

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/-! ### V14SavingPureCheckPaid0 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem pos_more {m n : Nat} (h : ∀ i < m, 0 < B i)
    (he : inspectAll (fun i => decide (0 < B (m+i))) n = true) : ∀ i < m+n, 0 < B i := by
  intro i hi
  by_cases h₀ : i < m
  · exact h i h₀
  have ht := inspect_spec _ he (show i-m < n by omega)
  simp only [Nat.add_sub_of_le (Nat.le_of_not_lt h₀),decide_eq_true_eq] at ht
  exact ht
theorem pos_b_0 : ∀ i < 0, 0 < B i := by omega
theorem pos_b_256 : ∀ i < 256, 0 < B i := pos_more (n:=256) pos_b_0 (by decide +kernel)
theorem pos_b_512 : ∀ i < 512, 0 < B i := pos_more (n:=256) pos_b_256 (by decide +kernel)
theorem pos_b_768 : ∀ i < 768, 0 < B i := pos_more (n:=256) pos_b_512 (by decide +kernel)
theorem pos_b_1024 : ∀ i < 1024, 0 < B i := pos_more (n:=256) pos_b_768 (by decide +kernel)
theorem pos_b_1280 : ∀ i < 1280, 0 < B i := pos_more (n:=256) pos_b_1024 (by decide +kernel)
theorem pos_b_1536 : ∀ i < 1536, 0 < B i := pos_more (n:=256) pos_b_1280 (by decide +kernel)
theorem pos_b_1792 : ∀ i < 1792, 0 < B i := pos_more (n:=256) pos_b_1536 (by decide +kernel)
theorem pos_b_2048 : ∀ i < 2048, 0 < B i := pos_more (n:=256) pos_b_1792 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end
end

/- Source module: V14SavingPureCheck01 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through1024 : ∀ i < 1024, Sound i := more (k:=256) through768 (by decide +kernel)
theorem through1280 : ∀ i < 1280, Sound i := more (k:=256) through1024 (by decide +kernel)
theorem through1536 : ∀ i < 1536, Sound i := more (k:=256) through1280 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck02 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through1792 : ∀ i < 1792, Sound i := more (k:=256) through1536 (by decide +kernel)
theorem through2048 : ∀ i < 2048, Sound i := more (k:=256) through1792 (by decide +kernel)
theorem through2304 : ∀ i < 2304, Sound i := more (k:=256) through2048 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck03 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through2560 : ∀ i < 2560, Sound i := more (k:=256) through2304 (by decide +kernel)
theorem through2816 : ∀ i < 2816, Sound i := more (k:=256) through2560 (by decide +kernel)
theorem through3072 : ∀ i < 3072, Sound i := more (k:=256) through2816 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck04 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through3328 : ∀ i < 3328, Sound i := more (k:=256) through3072 (by decide +kernel)
theorem through3584 : ∀ i < 3584, Sound i := more (k:=256) through3328 (by decide +kernel)
theorem through3840 : ∀ i < 3840, Sound i := more (k:=256) through3584 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck05 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through4096 : ∀ i < 4096, Sound i := more (k:=256) through3840 (by decide +kernel)
theorem through4352 : ∀ i < 4352, Sound i := more (k:=256) through4096 (by decide +kernel)
theorem through4608 : ∀ i < 4608, Sound i := more (k:=256) through4352 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck06 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through4864 : ∀ i < 4864, Sound i := more (k:=256) through4608 (by decide +kernel)
theorem through5120 : ∀ i < 5120, Sound i := more (k:=256) through4864 (by decide +kernel)
theorem through5376 : ∀ i < 5376, Sound i := more (k:=256) through5120 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck07 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through5632 : ∀ i < 5632, Sound i := more (k:=256) through5376 (by decide +kernel)
theorem through5888 : ∀ i < 5888, Sound i := more (k:=256) through5632 (by decide +kernel)
theorem through6144 : ∀ i < 6144, Sound i := more (k:=256) through5888 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck08 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through6400 : ∀ i < 6400, Sound i := more (k:=256) through6144 (by decide +kernel)
theorem through6656 : ∀ i < 6656, Sound i := more (k:=256) through6400 (by decide +kernel)
theorem through6912 : ∀ i < 6912, Sound i := more (k:=256) through6656 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck09 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through7168 : ∀ i < 7168, Sound i := more (k:=256) through6912 (by decide +kernel)
theorem through7424 : ∀ i < 7424, Sound i := more (k:=256) through7168 (by decide +kernel)
theorem through7680 : ∀ i < 7680, Sound i := more (k:=256) through7424 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck10 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through7936 : ∀ i < 7936, Sound i := more (k:=256) through7680 (by decide +kernel)
theorem through8192 : ∀ i < 8192, Sound i := more (k:=256) through7936 (by decide +kernel)
theorem through8448 : ∀ i < 8448, Sound i := more (k:=256) through8192 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck11 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through8704 : ∀ i < 8704, Sound i := more (k:=256) through8448 (by decide +kernel)
theorem through8960 : ∀ i < 8960, Sound i := more (k:=256) through8704 (by decide +kernel)
theorem through9216 : ∀ i < 9216, Sound i := more (k:=256) through8960 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck12 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through9472 : ∀ i < 9472, Sound i := more (k:=256) through9216 (by decide +kernel)
theorem through9728 : ∀ i < 9728, Sound i := more (k:=256) through9472 (by decide +kernel)
theorem through9984 : ∀ i < 9984, Sound i := more (k:=256) through9728 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck13 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through10240 : ∀ i < 10240, Sound i := more (k:=256) through9984 (by decide +kernel)
theorem through10496 : ∀ i < 10496, Sound i := more (k:=256) through10240 (by decide +kernel)
theorem through10752 : ∀ i < 10752, Sound i := more (k:=256) through10496 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck14 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through11008 : ∀ i < 11008, Sound i := more (k:=256) through10752 (by decide +kernel)
theorem through11264 : ∀ i < 11264, Sound i := more (k:=256) through11008 (by decide +kernel)
theorem through11520 : ∀ i < 11520, Sound i := more (k:=256) through11264 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/- Source module: V14SavingPureCheck15 -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through11776 : ∀ i < 11776, Sound i := more (k:=256) through11520 (by decide +kernel)
theorem through11963 : ∀ i < 11963, Sound i := more (k:=187) through11776 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end
