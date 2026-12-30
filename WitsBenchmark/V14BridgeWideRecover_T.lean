/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeWideGrid


public import WitsBenchmark.V13EndPathACTrunc_M

/- Source module: V14BridgeWideData -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Wide
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 3200
set_option Elab.async false

def valuesW : Fin 29 → ℤ := ![55315783558463208407321786, 54967958163791068970697796, 53928907219969719890928230, 52211629870122361079939657, 49837809795500218331167518, 46837206748215628603706655, 43247601243354445577843661, 39114186095075308270292798, 34488847322060823063925832, 29429776947932957831161783, 24000643275372747054452958, 18269650527811224606401683, 12308930384535178838159796, 6193380356131454779968514, -965224414433, -6193381340378693526976214, -12308934272199540815712810, -18269659092440347060493301, -24000658056034145707654853, -29429799171925712760052892, -34488877843538190337986453, -39114225352050451930904611, -43247649235738907218285171, -46837263038091561244018843, -49837873528776717829988359, -52211699819342354481336099, -53928981846222261522215675, -54968035693403766656619100, -55315862072362303678776908]
theorem values_OK : ∀ i, |(∑ j, matW i j * valuesW j) -
    (if i=1 then (55316:ℤ)*10^71 else 0)| ≤ 10^71 := by decide +kernel

end Wits.Gaussian.V14.Inward.Reach.Joint.Wide
end
end

/- Source module: V14BridgeWideRecover_T -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Wide
open V13.FixedPath
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
def rW (j : Fin 29) : ℝ := (meshW j:ℝ)/10^6
def bW (i j : Fin 29) : ℝ := (matW i j:ℝ)/10^50
def yW (j : Fin 29) : ℝ := (valuesW j:ℝ)/10^36
def sol (q : Fin 29 → ℝ) (i : Fin 29) := ∑ j, bW i j*q j

theorem rBound (j : Fin 29) : |rW j| ≤ 1 := by
  have h : |(meshW j:ℝ)| ≤ 10^6 := by exact_mod_cast nodes_OK j
  rw [rW,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^6),div_le_iff₀ (by positivity),one_mul]
  exact h

theorem bBound (i j : Fin 29) : |bW i j| ≤ 320000000 := by
  have h : |(matW i j:ℝ)| ≤ 320000000*10^50 := by exact_mod_cast matrices_OK i j
  rw [bW,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^50),div_le_iff₀ (by positivity)]
  exact h


theorem fit (i : Fin 29) : |sol yW i - slope i| ≤ 1e-15 := by
  have h : |(∑ j, (matW i j:ℝ)*(valuesW j:ℝ)) -
    (if i=1 then (55316:ℝ)*10^71 else 0)| ≤ 10^71 := by exact_mod_cast values_OK i
  simp only [sol,bW,yW,div_mul_div_comm,←Finset.sum_div,slope]
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity :
    (0:ℝ)<10^50*10^36),div_le_iff₀ (by positivity)]
  convert h using 1
  · split <;> ring_nf
  · norm_num


/-- The remaining numerical input. These are samples of a specified real
    function. The integer checks on the proposed table do not imply this. -/
def SampleCheck : Prop :=
  ∀ j, |truncForce (pinned+0.00026*rW j) - yW j| ≤ 1e-24


end Wits.Gaussian.V14.Inward.Reach.Joint.Wide
end
end
