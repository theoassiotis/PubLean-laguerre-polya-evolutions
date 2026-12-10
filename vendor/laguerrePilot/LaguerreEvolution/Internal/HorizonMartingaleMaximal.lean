module

public import LaguerreEvolution.Internal.CountableMartingaleMaximal
import Mathlib.Tactic

/-! Countable deterministic maximal bounds using ONLY a finite-horizon L¹ cap. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

lemma countable_martingale_maximal_on_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (T : ℝ≥0) (R : ℝ)
    (hR : ∀ t ≤ T, (∫ ω, ‖M t ω‖ ∂P) ≤ R)
    (u : ℕ → ℝ≥0) (hu : ∀ n, u n ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ ‖M (u n) ω‖} ≤ ENNReal.ofReal R := by
  classical
  let A := fun N : ℕ => {ω | ∃ n ≤ N, (ε : ℝ) ≤ ‖M (u n) ω‖}
  have hmono : Monotone A := by
    intro N K hNK ω
    rintro ⟨n, hn, hε⟩
    exact ⟨n, hn.trans hNK, hε⟩
  have heq : {ω | ∃ n, (ε : ℝ) ≤ ‖M (u n) ω‖} = ⋃ N, A N := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, A]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, n, le_rfl, hn⟩
    · rintro ⟨N, n, _, hn⟩; exact ⟨n, hn⟩
  rw [heq, hmono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  have hset : A N = {ω | ∃ t ∈ (Finset.range (N + 1)).image u, (ε : ℝ) ≤ ‖M t ω‖} := by
    ext ω
    simp only [A, mem_ofPred_eq, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
      exists_exists_and_eq_and]
  rw [hset]
  refine (finite_martingale_maximal ℱ M hM _ ε).trans (ENNReal.ofReal_le_ofReal (hR _ ?_))
  apply Finset.sup_le
  intro t ht
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
  exact hu n

end LaguerreGeneral.Internal
