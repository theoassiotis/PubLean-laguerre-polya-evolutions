import ISDE.Finite.MatrixDufresneReduction
import ISDE.Intertwiners.HaarFiniteCorners
import Mathlib.MeasureTheory.Group.LIntegral

/-! The isotropic matrix lift of the spectral identification in
Rider–Valkó, arXiv:1409.1954v1, Proposition 13. -/

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE

open ISDE.Finite CauchyMoments
open OV.MatrixModel (UnitaryMatrix unitaryHaar)

private theorem continuous_joint_hermitianConjugate (N : ℕ) :
    Continuous (fun p : Hermitian N × UnitaryMatrix N => hermitianConjugate p.2 p.1) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun p : Hermitian N × UnitaryMatrix N =>
    (p.2 : ComplexMatrix N) * p.1.val * star (p.2 : ComplexMatrix N))
  exact (((continuous_subtype_val.comp continuous_snd).matrix_mul
    (continuous_subtype_val.comp continuous_fst)).matrix_mul
      (continuous_star.comp (continuous_subtype_val.comp continuous_snd)))

private theorem hermitianConjugate_compose {N : ℕ} (U V : UnitaryMatrix N) (H : Hermitian N) :
    hermitianConjugate U (hermitianConjugate V H) = hermitianConjugate (U * V) H := by
  apply Subtype.ext
  have hm : ((U * V : UnitaryMatrix N) : ComplexMatrix N) =
      (U : ComplexMatrix N) * (V : ComplexMatrix N) := rfl
  simp only [hermitianConjugate_coe, hm, star_mul, Matrix.mul_assoc]

/-- A unitarily invariant Hermitian law is determined by its ordered spectral law. -/
theorem hermitianLaw_eq_of_unitary_invariant_of_orderedSpectrum {N : ℕ}
    {μ ν : Measure (Hermitian N)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ U : UnitaryMatrix N, μ.map (hermitianConjugate U) = μ)
    (hν : ∀ U : UnitaryMatrix N, ν.map (hermitianConjugate U) = ν)
    (hSpectrum : μ.map orderedHermitianEigenvalues = ν.map orderedHermitianEigenvalues) :
    μ = ν := by
  apply Measure.ext_of_lintegral
  intro f hf
  let h (H : Hermitian N) (U : UnitaryMatrix N) := f (hermitianConjugate U H)
  let A (x : Fin N → ℝ) := ∫⁻ U, h (hermitianDiagonal x) U ∂unitaryHaar N
  have hj : Measurable (Function.uncurry h) :=
    hf.comp (continuous_joint_hermitianConjugate N).measurable
  have hA : Measurable A :=
    (hj.comp (continuous_hermitianDiagonal.prodMap continuous_id).measurable).lintegral_prod_right'
  have he (H : Hermitian N) :
      (∫⁻ U, h H U ∂unitaryHaar N) = A (orderedHermitianEigenvalues H) := by
    obtain ⟨V, hV⟩ := exists_unitary_conjugate_orderedDiagonal H
    unfold A
    rw [← hV]
    simp_rw [h, hermitianConjugate_compose]
    exact (lintegral_mul_right_eq_self (μ := unitaryHaar N)
      (fun U => f (hermitianConjugate U H)) V).symm
  have havg (m : Measure (Hermitian N)) [IsFiniteMeasure m]
      (hm : ∀ U : UnitaryMatrix N, m.map (hermitianConjugate U) = m) :
      (∫⁻ H, f H ∂m) = ∫⁻ x, A x ∂m.map orderedHermitianEigenvalues := by
    calc
      _ = ∫⁻ U, ∫⁻ H, h H U ∂m ∂unitaryHaar N := by
        apply Eq.symm
        calc
          _ = ∫⁻ U, ∫⁻ H, f H ∂m ∂unitaryHaar N := by
            apply lintegral_congr
            intro U
            calc
              _ = ∫⁻ H, f H ∂m.map (hermitianConjugate U) :=
                (lintegral_map hf (measurable_hermitianConjugate U)).symm
              _ = _ := by rw [hm U]
          _ = _ := by simp
      _ = ∫⁻ H, ∫⁻ U, h H U ∂unitaryHaar N ∂m :=
        (lintegral_lintegral_swap hj.aemeasurable).symm
      _ = _ := by simp_rw [he, lintegral_map hA continuous_orderedHermitianEigenvalues.measurable]
  rw [havg μ hμ, havg ν hν, hSpectrum]

/-- The physical limiting Gram law inherits conjugation invariance
from the zero-start matrix transitions. -/
theorem matrixHalfGramEquilibrium_map_conjugate (η : ℝ) {N : ℕ} (hN : 0 < N)
    (hη : -1 < η) (U : UnitaryMatrix N) :
    ((matrixHalfGramEquilibrium η N hN hη).toMeasure.map
      (Subtype.val : PositiveHermitian N → Hermitian N)).map (hermitianConjugate U) =
      (matrixHalfGramEquilibrium η N hN hη).toMeasure.map Subtype.val := by
  let μ := matrixHalfGramEquilibrium η N hN hη
  let H := zeroPositiveHermitian N
  let C := positiveHermitianConjugate U
  let P := matrixMarkovSemigroup η N
  let m (t : Time) : ProbabilityMeasure (PositiveHermitian N) :=
    let _ := P.markov t
    (P.kernel t H).toProbabilityMeasure
  have hC : Continuous C := continuous_positiveHermitianConjugate U
  have h0 : C H = H := by
    apply Subtype.ext
    apply Subtype.ext
    simp [C, H, positiveHermitianConjugate, zeroPositiveHermitian, hermitianConjugate_coe]
  have he (t : Time) : (m t).map C = m t := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P.kernel t H).map C = P.kernel t H
    change positiveHermitianConjugate U H = H at h0
    rw [← matrixMarkovSemigroup_unitary η t U H, h0]
  have hm : Tendsto m atTop (𝓝 μ) := matrixMarkovSemigroup_tendsto_halfGramEquilibrium η hN hη H
  have ht := (ProbabilityMeasure.continuous_map hC).continuousAt.tendsto.comp hm
  have hμ : μ.map C = μ := tendsto_nhds_unique
    (ht.congr (fun t => he t)) hm
  let S : PositiveHermitian N → Hermitian N := Subtype.val
  change (μ.toMeasure.map S).map (hermitianConjugate U) = μ.toMeasure.map S
  have hS : Measurable S := measurable_subtype_coe
  have hcomp : hermitianConjugate U ∘ S = S ∘ C := rfl
  rw [Measure.map_map (measurable_hermitianConjugate U) hS, hcomp,
    ← Measure.map_map hS hC.measurable]
  exact congrArg (fun m : ProbabilityMeasure (PositiveHermitian N) => m.toMeasure.map S) hμ

/-- The normalized ordered inverse-Wishart spectrum identifies the
entire half-Gram matrix law by its unitary invariance. -/
theorem complexDufresneInverseLaguerreAt_of_spectralDensity
    {η : ℝ} {N : ℕ} (hN : 0 < N) (hη : -1 < η)
    (hSpec : let raw := sourceInverseLaguerreRaw η N
      (finiteMatrixHalfGramEquilibrium η N hN hη).toMeasure.map Subtype.val =
        (raw univ)⁻¹ • raw) :
    ComplexDufresneInverseLaguerreAt η N hN hη := by
  dsimp only at hSpec
  let μ := (matrixHalfGramEquilibrium η N hN hη).toMeasure.map
    (Subtype.val : PositiveHermitian N → Hermitian N)
  let ρ := sourceInverseLaguerreRaw η N
  let A := ENNReal.ofReal (cauchyOrderedAngularConstant N)
  let c := (ρ univ)⁻¹ * A⁻¹
  let ν := c • (hermitianEntryMeasure N).withDensity (sourceInverseLaguerreMatrixWeight η)
  have hA : A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (cauchyOrderedAngularConstant_pos N)
  have hAt : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hρ := sourceInverseLaguerreRaw_mass ⟨η, hη⟩ N
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hρ.finite.ne)
    (ENNReal.inv_ne_zero.mpr hAt)
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hρ.positive.ne')
    (ENNReal.inv_ne_top.mpr hA)
  have hν : ν.map orderedHermitianEigenvalues = (ρ univ)⁻¹ • ρ := by
    dsimp only [ν]
    rw [Measure.map_smul _ continuous_orderedHermitianEigenvalues.measurable.aemeasurable,
      map_sourceInverseLaguerreMatrixWeight, smul_smul]
    change (((ρ univ)⁻¹ * A⁻¹) * A) • ρ = _
    rw [mul_assoc, ENNReal.inv_mul_cancel hA hAt, mul_one]
  have hμ : μ.map orderedHermitianEigenvalues = (ρ univ)⁻¹ • ρ := by
    rw [← hSpec]
    change ((matrixHalfGramEquilibrium η N hN hη).toMeasure.map
      (Subtype.val : PositiveHermitian N → Hermitian N)).map orderedHermitianEigenvalues =
      ((matrixHalfGramEquilibrium η N hN hη).toMeasure.map positiveHermitianEigenvalues).map Subtype.val
    rw [Measure.map_map continuous_orderedHermitianEigenvalues.measurable measurable_subtype_coe,
      Measure.map_map measurable_subtype_coe continuous_positiveHermitianEigenvalues.measurable]
    rfl
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_orderedHermitianEigenvalues.measurable.aemeasurable).mp
      (hν.symm ▸ hμ ▸ inferInstanceAs (IsProbabilityMeasure (μ.map orderedHermitianEigenvalues)))
  have hw : Measurable (sourceInverseLaguerreMatrixWeight (N := N) η) := by
    unfold sourceInverseLaguerreMatrixWeight sourceInverseLaguerreBody
    apply Measurable.ite
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        ((measurable_pi_apply i).comp continuous_orderedHermitianEigenvalues.measurable)
    · apply ENNReal.measurable_ofReal.comp
      apply Finset.measurable_prod
      intro i _
      have hi := (measurable_pi_apply i).comp continuous_orderedHermitianEigenvalues.measurable
      exact (hi.pow_const _).mul (measurable_const.div hi).exp
    · exact measurable_const
  have hclass : HermitianClassFunction (sourceInverseLaguerreMatrixWeight (N := N) η) :=
    fun U H => by simp only [sourceInverseLaguerreMatrixWeight, orderedHermitianEigenvalues_conjugate]
  refine ⟨c, hc, hct, ?_⟩
  apply hermitianLaw_eq_of_unitary_invariant_of_orderedSpectrum
  · exact matrixHalfGramEquilibrium_map_conjugate η hN hη
  · intro U
    change (c • (hermitianEntryMeasure N).withDensity _).map _ = _
    rw [Measure.map_smul _ (measurable_hermitianConjugate U).aemeasurable,
      map_hermitianEntryMeasure_withDensity_conjugate U _ hw hclass]
  · exact hμ.trans hν.symm

end ISDE
