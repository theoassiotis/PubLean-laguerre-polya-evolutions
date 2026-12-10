import ISDE.Characteristic.MixedFiniteScaling
import OV.InverseLaguerreConsistency
import OrbitalBetaRandomEntire.CoherenceAdapter

/-!
# Native inverse-Laguerre rows and the enhanced positive boundary

The pinned RandomEntire rows use exponential scale two. The checked
unitary Dixon–Anderson adapter identifies their coherence with the
positive links of this project. The uniform approximation theorem then
gives weak convergence of their scaled enhanced embeddings.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations OrbitalBetaRandomEntire ISDE.Approximation

private theorem ae_nativeInverseLaguerreRow_pos (η : OV.Ensembles.ILParameter) (N : ℕ) :
    ∀ᵐ b ∂(OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure, ∀ i, 0 < b.x i := by
  have hs : ∀ᵐ b ∂OV.Ensembles.ilUnnormalized 2 η.value N, ∀ i, 0 < b.x i := by
    unfold OV.Ensembles.ilUnnormalized
    apply (ae_withDensity_iff (OV.Ensembles.measurable_ilWeight 2 η.value N).ennreal_ofReal).mpr
    filter_upwards [] with b hb
    by_contra! h
    obtain ⟨i, hi⟩ := h
    exact hb (by rw [OV.Ensembles.ilWeight_eq_zero_of_not_pos 2 η.value b
      (fun h => (not_lt_of_ge hi) (h i)), ENNReal.ofReal_zero])
  rw [OV.Ensembles.inverseLaguerreRow]
  exact Measure.ae_smul_measure hs _

/-- The pinned native inverse-Laguerre row at β=2, on the positive row
carrier used by the diffusion. -/
noncomputable def nativeInverseLaguerrePositiveRow (η : OV.Ensembles.ILParameter) (N : ℕ) :
    ProbabilityMeasure (WFin N) :=
  (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).map (nonnegativeRow ∘ ofTuple)

private theorem map_orbitalRow_nativeInverseLaguerrePositiveRow
    (η : OV.Ensembles.ILParameter) (N : ℕ) :
    (nativeInverseLaguerrePositiveRow η N).toMeasure.map orbitalRow =
      (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure.map ofTuple := by
  rw [nativeInverseLaguerrePositiveRow, ProbabilityMeasure.toMeasure_map, Measure.map_map
    continuous_orbitalRow.measurable (continuous_nonnegativeRow.measurable.comp (measurable_ofTuple N))]
  apply Measure.map_congr
  filter_upwards [ae_nativeInverseLaguerreRow_pos η N] with b hb
  apply Subtype.ext
  funext i
  exact max_eq_left (hb i).le

/-- The positive carrier has the same ambient row law as the native
inverse-Laguerre law. -/
theorem nativeInverseLaguerrePositiveRow_map_val
    (η : OV.Ensembles.ILParameter) (N : ℕ) :
    (nativeInverseLaguerrePositiveRow η N).toMeasure.map Subtype.val =
      (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure.map OV.Tuple.x := by
  rw [nativeInverseLaguerrePositiveRow, ProbabilityMeasure.toMeasure_map, Measure.map_map
    (measurable_subtype_coe : Measurable (Subtype.val : WFin N → Fin N → ℝ))
    (continuous_nonnegativeRow.measurable.comp (measurable_ofTuple N))]
  apply Measure.map_congr
  filter_upwards [ae_nativeInverseLaguerreRow_pos η N] with b hb
  funext i
  exact max_eq_left (hb i).le

private theorem nativeInverseLaguerrePositiveRow_coherent (η : OV.Ensembles.ILParameter) (n : ℕ) :
    positiveDALink n ∘ₘ (nativeInverseLaguerrePositiveRow η (n+2)).toMeasure =
      (nativeInverseLaguerrePositiveRow η (n+1)).toMeasure := by
  apply (measurableEmbedding_orbitalRow (n+1)).map_injective
  let ν := (nativeInverseLaguerrePositiveRow η (n+2)).toMeasure
  let μ := (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η (n+2)).toMeasure
  let K := dixonAnderson (.finite thetaOne) n
  let L := OV.Orbital.dixonAndersonKernel (n+1) thetaOne.val thetaOne.property
  calc
    _ = Measure.bind (ν.map orbitalRow) K := by
      change (Measure.bind ν (positiveDALink n)).map orbitalRow = _
      rw [Measure.map_bind (Kernel.aemeasurable _) continuous_orbitalRow.measurable.aemeasurable,
        Measure.bind_map continuous_orbitalRow.measurable.aemeasurable (Kernel.aemeasurable _)]
      simp_rw [K, map_positiveDALink]
    _ = Measure.bind (μ.map ofTuple) K := by
      dsimp only [ν, μ]
      rw [map_orbitalRow_nativeInverseLaguerrePositiveRow]
    _ = (Measure.bind μ L).map ofTuple := by
      rw [Measure.bind_map (measurable_ofTuple (n+2)).aemeasurable (Kernel.aemeasurable _),
        Measure.map_bind (Kernel.aemeasurable _) (measurable_ofTuple (n+1)).aemeasurable]
      simp_rw [K, L, native_dixonAnderson_map_ofTuple]
    _ = _ := by
      have h := OV.Ensembles.inverseLaguerre_consistent 2 (by norm_num) η (n+1)
      have h' : Measure.bind μ L =
          (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η (n+1)).toMeasure := by
        norm_num [L, μ, thetaOne] at h ⊢
        exact h
      rw [h', map_orbitalRow_nativeInverseLaguerrePositiveRow]

/-- The native scale-two inverse-Laguerre family in the physical positive
Dixon–Anderson convention. -/
noncomputable def nativeInverseLaguerrePositiveFamily (η : OV.Ensembles.ILParameter) :
    CoherentFamily (E := fun n => WFin (n+1)) positiveDALink :=
  ⟨fun n => nativeInverseLaguerrePositiveRow η (n+1), nativeInverseLaguerrePositiveRow_coherent η⟩

/-- The actual enhanced boundary limit of the native scale-two rows. -/
noncomputable def nativeInverseLaguerrePositiveBoundary (η : OV.Ensembles.ILParameter) :
    ProbabilityMeasure OmegaPlus :=
  positiveOrbitalProbabilityBoundary.identify.symm (nativeInverseLaguerrePositiveFamily η)

/-- The enhanced native law carries the exact coherent finite marginals. -/
theorem coherentFiniteInitialLaw_nativeInverseLaguerrePositiveBoundary
    (η : OV.Ensembles.ILParameter) (n : ℕ) :
    coherentFiniteInitialLaw (nativeInverseLaguerrePositiveBoundary η) n =
      nativeInverseLaguerrePositiveRow η (n+1) := by
  rw [coherentFiniteInitialLaw, nativeInverseLaguerrePositiveBoundary, MeasurableEquiv.apply_symm_apply]
  rfl

/-- Weak convergence on the enhanced state space, including its trace
coordinate, from the actual scale-two finite row laws. -/
theorem tendsto_nativeInverseLaguerrePositiveRow_embedUnscaled
    (η : OV.Ensembles.ILParameter) :
    Tendsto (fun n => (nativeInverseLaguerrePositiveRow η (n+1)).map embedUnscaled)
      atTop (𝓝 (nativeInverseLaguerrePositiveBoundary η)) := by
  simpa only [coherentFiniteInitialLaw_nativeInverseLaguerrePositiveBoundary] using
    tendsto_coherentFiniteInitialLaw_embedUnscaled (nativeInverseLaguerrePositiveBoundary η)

end ISDE
