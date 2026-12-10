module

public import LaguerreEvolution.Internal.HorizonMartingaleMaximal
public import LaguerreEvolution.Internal.GeometricProbabilityControl
public import LaguerreEvolution.Internal.ContinuousProcessLimits
import Mathlib.Tactic

/-! A produced common-event horizon bound from actual martingale energies. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma ae_eventually_martingale_small_on_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ n, Martingale (M n) ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => M n t ω))
    (h2 : ∀ n t, MemLp (M n t) 2 P) (T : ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n t, t ≤ T → (∫ ω, M n t ω ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ T, ‖M n t ω‖ ≤ (3 / 4 : ℝ) ^ n := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let u₀ := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let u := fun n => (u₀ n).val
  have hu (n) : u n ≤ T := (u₀ n).property.2
  let A := fun n => {ω | ∃ k, (3 / 4 : ℝ) ^ n ≤ ‖M n (u k) ω‖}
  have hb (n) : (3 / 4 : ℝ) ^ n * P.real (A n) ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n := by
    have hm := countable_martingale_maximal_on_horizon ℱ (M n) (hM n) T
      (Real.sqrt C * (1 / 2 : ℝ) ^ n)
      (fun t ht => integral_norm_le_sqrt_geometric_energy (M n t) (h2 n t) C hC n (he n t ht))
      u hu ((3 / 4 : ℝ≥0) ^ n)
    have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hm
    simpa only [A, measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_ofNat, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n)] using hr
  have hbc := ae_eventually_notMem_of_geometric_probability A (Real.toNNReal (Real.sqrt C))
    (fun n => by simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hb n)
  filter_upwards [hbc, ae_all_iff.mpr hc] with ω hω hcω
  filter_upwards [hω] with n hn t ht
  have hd := TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) T)
  exact hd.induction_on (p := fun s : Icc (0 : ℝ≥0) T => ‖M n s.val ω‖ ≤ (3 / 4 : ℝ) ^ n)
    (⟨t, bot_le, ht⟩ : Icc (0 : ℝ≥0) T)
    (isClosed_le ((hcω n).comp continuous_subtype_val).norm continuous_const)
    (fun k => (lt_of_not_ge (fun h => hn ⟨k, h⟩)).le)

end LaguerreGeneral.Internal
