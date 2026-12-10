import ISDE.Finite.FiniteIntertwiningFromDensity
import ISDE.Finite.StrictDoobSemigroup

/-! Equation (100) for the actual Markov semigroups on the strict positive
chambers. The adjacent link is the restriction of the Dixon–Anderson link
to its full-measure strict target. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- The strictly decreasing positive chamber includes into the closed
decreasing nonnegative chamber. -/
def strictPositiveChamberInclusion (N : ℕ) : strictPositiveFiniteChamber N → WFin N :=
  fun x => ⟨x.val, x.property.1.antitone, fun i => (x.property.2 i).le⟩

theorem range_strictPositiveChamberInclusion (N : ℕ) :
    range (strictPositiveChamberInclusion N) =
      Subtype.val ⁻¹' strictPositiveFiniteChamber N := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

theorem measurableEmbedding_strictPositiveChamberInclusion (N : ℕ) :
    MeasurableEmbedding (strictPositiveChamberInclusion N) := by
  have he : IsEmbedding (strictPositiveChamberInclusion N) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine he.measurableEmbedding ?_
  rw [range_strictPositiveChamberInclusion]
  exact (isOpen_strictPositiveFiniteChamber N).measurableSet.preimage measurable_subtype_coe

/-- The adjacent Dixon–Anderson link on strictly decreasing, strictly
positive rows at both levels. -/
noncomputable def strictPositiveDALink (n : ℕ) :
    Kernel (strictPositiveFiniteChamber (n + 2)) (strictPositiveFiniteChamber (n + 1)) :=
  ((positiveDALink n).comap (strictPositiveChamberInclusion (n + 2))
    (measurableEmbedding_strictPositiveChamberInclusion (n + 2)).measurable).comapRight
    (measurableEmbedding_strictPositiveChamberInclusion (n + 1))

/-- Including the strict target into its closed chamber restores the
original adjacent link exactly. -/
theorem map_strictPositiveDALink (n : ℕ) (x : strictPositiveFiniteChamber (n + 2)) :
    (strictPositiveDALink n x).map (strictPositiveChamberInclusion (n + 1)) =
      positiveDALink n (strictPositiveChamberInclusion (n + 2) x) := by
  rw [strictPositiveDALink, Kernel.comapRight_apply, Kernel.comap_apply,
    (measurableEmbedding_strictPositiveChamberInclusion (n + 1)).map_comap,
    range_strictPositiveChamberInclusion]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_positiveDALink_strict n (strictPositiveChamberInclusion (n + 2) x) x.property.1)

instance (n : ℕ) : IsMarkovKernel (strictPositiveDALink n) := by
  constructor
  intro x
  constructor
  have h := congrArg (fun μ : Measure (WFin (n + 1)) => μ univ) (map_strictPositiveDALink n x)
  rw [Measure.map_apply (measurableEmbedding_strictPositiveChamberInclusion (n + 1)).measurable
    MeasurableSet.univ, preimage_univ] at h
  exact h.trans measure_univ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_finiteDoobDensity_nonneg (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∈ strictPositiveFiniteChamber N) :
    ∀ᵐ y ∂positiveChamberLebesgue N, 0 ≤ finiteDoobDensity D η N t ht x y := by
  rw [positiveChamberLebesgue_eq_strictPositive]
  filter_upwards [self_mem_ae_restrict (isOpen_strictPositiveFiniteChamber N).measurableSet] with y hy
  unfold finiteDoobDensity
  exact mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) (div_nonneg (descendingVandermonde_pos hy.1).le
      (descendingVandermonde_pos hx.1).le))
    (scalarRankTransitionDeterminant_nonneg D η t ht x y hx hy)

/-- The genuine finite Markov semigroups in (78) intertwine through the
adjacent Dixon–Anderson link on the strict positive chambers, for all times. -/
theorem strictPositiveDALink_intertwines_strictDoobSemigroup
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (n : ℕ) (t : ℝ≥0) :
    strictPositiveDALink n ∘ₖ (strictDoobSemigroup D η (n + 2)).kernel t =
      (strictDoobSemigroup D η (n + 1)).kernel t ∘ₖ strictPositiveDALink n := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [(strictDoobSemigroup D η (n + 2)).zero, (strictDoobSemigroup D η (n + 1)).zero,
      Kernel.comp_id, Kernel.id_comp]
  apply Kernel.ext
  intro x
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact bind_adjacent_eq_of_ambientFiniteDoobDensities D η n t ht
    (strictPositiveChamberInclusion (n + 2)) (strictPositiveChamberInclusion (n + 1))
    (measurableEmbedding_strictPositiveChamberInclusion (n + 2))
    (measurableEmbedding_strictPositiveChamberInclusion (n + 1))
    ((strictDoobSemigroup D η (n + 2)).kernel t x) (strictPositiveDALink n x)
    (strictPositiveDALink n) ((strictDoobSemigroup D η (n + 1)).kernel t)
    (strictPositiveChamberInclusion (n + 2) x) x.property.1
    (map_strictDoobSemigroup D η t ht x) (ae_finiteDoobDensity_nonneg D η t ht x.property)
    (map_strictPositiveDALink n x) (map_strictPositiveDALink n)
    (fun y _ _ => map_strictDoobSemigroup D η t ht y)
    (fun _ hy hy0 => ae_finiteDoobDensity_nonneg D η t ht ⟨hy, hy0⟩)

end ISDE.Finite
