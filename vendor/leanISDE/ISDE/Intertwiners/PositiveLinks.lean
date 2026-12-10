import ISDE.Intertwiners.OrbitalLinks

/-! Restriction of the finite and boundary orbital laws to the positive
chambers in (36), (39)–(42) of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

@[simp] theorem range_orbitalRow (N : ℕ) :
    range (orbitalRow : WFin N → Row N) = nonnegativeOrbitalRows N := by
  ext b
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property.2
  · intro hb
    exact ⟨⟨b.val, b.property, hb⟩, Subtype.ext rfl⟩

theorem isClosedEmbedding_orbitalRow (N : ℕ) :
    IsClosedEmbedding (orbitalRow : WFin N → Row N) := by
  refine ⟨?_, by rw [range_orbitalRow]; exact isClosed_nonnegativeOrbitalRows N⟩
  exact IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal

theorem measurableEmbedding_orbitalRow (N : ℕ) :
    MeasurableEmbedding (orbitalRow : WFin N → Row N) :=
  (isClosedEmbedding_orbitalRow N).measurableEmbedding

private theorem measure_range_eq_one_of_ae {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {A : Set S}
    (h : ∀ᵐ x ∂μ, x ∈ A) : μ A = 1 := by
  have he := congrArg (fun ν : Measure S => ν univ) (Measure.restrict_eq_self_of_ae_mem h)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ] at he
  exact he

/-- Adjacent Markov link as a kernel on the positive chambers (36). -/
noncomputable def positiveDALink (n : ℕ) : Kernel (WFin (n + 2)) (WFin (n + 1)) :=
  ((dixonAnderson (.finite thetaOne) n).comap orbitalRow continuous_orbitalRow.measurable).comapRight
    (measurableEmbedding_orbitalRow (n + 1))

instance positiveDALink_isMarkov (n : ℕ) : IsMarkovKernel (positiveDALink n) := by
  unfold positiveDALink
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  rw [range_orbitalRow, Kernel.comap_apply]
  exact measure_range_eq_one_of_ae _
    (by
      filter_upwards [((dixonAnderson_spec (.finite thetaOne)).2 n (orbitalRow x)).1] with y hy
      exact fun i => (x.property.2 i.succ).trans (hy i).1)

/-- Boundary-to-level kernel restricted to the original enhanced
positive state space. -/
noncomputable def positiveBoundaryLink (k : ℕ) : Kernel OmegaPlus (WFin (k + 1)) :=
  ((boundaryDACorner k).comap orbitalPositive continuous_orbitalPositive.measurable).comapRight
    (measurableEmbedding_orbitalRow (k + 1))

instance positiveBoundaryLink_isMarkov (k : ℕ) : IsMarkovKernel (positiveBoundaryLink k) := by
  unfold positiveBoundaryLink
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  rw [range_orbitalRow, Kernel.comap_apply]
  exact measure_range_eq_one_of_ae _
    (boundaryDACorner_ae_nonnegative k x)

theorem map_positiveDALink (n : ℕ) (x : WFin (n + 2)) :
    (positiveDALink n x).map orbitalRow = dixonAnderson (.finite thetaOne) n (orbitalRow x) := by
  rw [positiveDALink, Kernel.comapRight_apply, Kernel.comap_apply,
    (measurableEmbedding_orbitalRow (n + 1)).map_comap, range_orbitalRow]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [((dixonAnderson_spec (.finite thetaOne)).2 n (orbitalRow x)).1] with y hy
  exact fun i => (x.property.2 i.succ).trans (hy i).1

theorem map_positiveBoundaryLink (k : ℕ) (x : OmegaPlus) :
    (positiveBoundaryLink k x).map orbitalRow = boundaryDACorner k (orbitalPositive x) := by
  rw [positiveBoundaryLink, Kernel.comapRight_apply, Kernel.comap_apply,
    (measurableEmbedding_orbitalRow (k + 1)).map_comap, range_orbitalRow]
  exact Measure.restrict_eq_self_of_ae_mem (boundaryDACorner_ae_nonnegative k x)

theorem positiveBoundaryLink_consistent (n : ℕ) :
    positiveDALink n ∘ₖ positiveBoundaryLink (n + 1) = positiveBoundaryLink n := by
  ext x S hS
  have he : ((positiveDALink n ∘ₖ positiveBoundaryLink (n + 1)) x).map orbitalRow =
      (positiveBoundaryLink n x).map orbitalRow := by
    rw [Kernel.comp_apply, map_positiveBoundaryLink,
      Measure.map_bind (Kernel.aemeasurable _) continuous_orbitalRow.measurable.aemeasurable]
    simp_rw [map_positiveDALink]
    rw [← Measure.bind_map continuous_orbitalRow.measurable.aemeasurable (Kernel.aemeasurable _),
      map_positiveBoundaryLink, ← Kernel.comp_apply, boundaryDACorner_consistent]
  exact congrArg (fun μ : Measure (WFin (n+1)) => μ S)
    ((measurableEmbedding_orbitalRow (n+1)).map_injective he)

end ISDE
