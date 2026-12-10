module

public import InterlacingDiffusions.BrownianSupport
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! The Brownian Y-link with its actual live, strict-chamber codomain.
Pullback through the subtype inclusion preserves the proved probability mass. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace InterlacingDiffusions

abbrev StrictY (n : ℕ) := ↥(strictChamber n)

theorem strictYEmbedding (n : ℕ) : MeasurableEmbedding ((↑) : StrictY n → (Fin n → ℝ)) :=
  MeasurableEmbedding.subtype_coe (measurableSet_strictChamber n)

def brownianLiveKernel (n : ℕ) : Kernel (StrictX n) (StrictY n) :=
  (brownianKernel n).comapRight (strictYEmbedding n)

instance isMarkovKernel_brownianLiveKernel (n : ℕ) :
    IsMarkovKernel (brownianLiveKernel n) := by
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  rw [Subtype.range_coe]
  exact (mem_ae_iff_prob_eq_one (measurableSet_strictChamber n)).mp
    (ae_strictMono_brownianKernel n x)

/-- Forgetting the strict-order proof recovers exactly the original printed Y law. -/
theorem brownianLiveKernel_map (n : ℕ) :
    (brownianLiveKernel n).map ((↑) : StrictY n → (Fin n → ℝ)) = brownianKernel n := by
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ measurable_subtype_coe, brownianLiveKernel,
    Kernel.comapRight_apply, (strictYEmbedding n).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_strictMono_brownianKernel n x)

theorem vandermonde_pos_live {n : ℕ} (y : StrictY n) : 0 < vandermonde y.val :=
  vandermonde_pos y.property

end InterlacingDiffusions
