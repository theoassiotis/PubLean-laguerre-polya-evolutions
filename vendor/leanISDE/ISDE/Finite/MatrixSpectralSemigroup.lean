import ISDE.Finite.MatrixSpectralC0
import ISDE.Intertwiners.FellerKernel

/-! Descent of a unitary-equivariant matrix semigroup to the closed
nonnegative eigenvalue chamber, as used in Proposition 3.5. -/

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianConjugate_coe hermitianConjugationContinuousEquiv)

variable {N : ℕ}

/-- Literal unitary conjugation restricts to the positive Hermitian cone. -/
noncomputable def positiveHermitianConjugate (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : PositiveHermitian N) : PositiveHermitian N := by
  refine ⟨hermitianConjugate U H.val, ?_⟩
  change (hermitianConjugate U H.val : ComplexMatrix N).PosSemidef
  rw [hermitianConjugate_coe]
  exact H.property.mul_mul_conjTranspose_same _

@[simp] theorem positiveHermitianConjugate_val (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : PositiveHermitian N) :
    (positiveHermitianConjugate U H).val = hermitianConjugate U H.val := rfl

theorem continuous_positiveHermitianConjugate (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Continuous (positiveHermitianConjugate U : PositiveHermitian N → PositiveHermitian N) :=
  ((hermitianConjugationContinuousEquiv U).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem positiveHermitianEigenvalues_conjugate (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : PositiveHermitian N) :
    positiveHermitianEigenvalues (positiveHermitianConjugate U H) = positiveHermitianEigenvalues H :=
  Subtype.ext (orderedHermitianEigenvalues_conjugate U _)

theorem exists_positiveHermitianConjugate_diagonal (H : PositiveHermitian N) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ, positiveHermitianConjugate U H =
      positiveHermitianDiagonal (positiveHermitianEigenvalues H) := by
  obtain ⟨U,hU⟩ := exists_unitary_conjugate_orderedDiagonal H.val
  exact ⟨U, Subtype.ext hU⟩

/-- The transition law obtained by starting at the diagonal and taking the spectrum. -/
noncomputable def spectralMatrixKernel (κ : Kernel (PositiveHermitian N) (PositiveHermitian N)) :
    Kernel (WFin N) (WFin N) :=
  (κ.comap positiveHermitianDiagonal continuous_positiveHermitianDiagonal.measurable).map
    positiveHermitianEigenvalues

instance spectralMatrixKernel_isMarkov (κ : Kernel (PositiveHermitian N) (PositiveHermitian N))
    [IsMarkovKernel κ] : IsMarkovKernel (spectralMatrixKernel κ) :=
  Kernel.IsMarkovKernel.map _ continuous_positiveHermitianEigenvalues.measurable

theorem spectralMatrixKernel_apply (κ : Kernel (PositiveHermitian N) (PositiveHermitian N))
    (x : WFin N) :
    spectralMatrixKernel κ x = (κ (positiveHermitianDiagonal x)).map positiveHermitianEigenvalues := by
  rw [spectralMatrixKernel, Kernel.map_apply _ continuous_positiveHermitianEigenvalues.measurable,
    Kernel.comap_apply]

/-- Equivariance gives equality of spectral transition laws for all
matrices of the same spectrum. This covers ties and zero coordinates. -/
theorem spectralMatrixKernel_apply_of_equivariant
    (κ : Kernel (PositiveHermitian N) (PositiveHermitian N))
    (hκ : ∀ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ H : PositiveHermitian N,
      κ (positiveHermitianConjugate U H) = (κ H).map (positiveHermitianConjugate U))
    (H : PositiveHermitian N) :
    spectralMatrixKernel κ (positiveHermitianEigenvalues H) = (κ H).map positiveHermitianEigenvalues := by
  obtain ⟨U,hU⟩ := exists_positiveHermitianConjugate_diagonal H
  rw [spectralMatrixKernel_apply, ← hU, hκ U,
    Measure.map_map continuous_positiveHermitianEigenvalues.measurable
      (continuous_positiveHermitianConjugate U).measurable]
  congr 1
  funext K
  exact positiveHermitianEigenvalues_conjugate U K

/-- An equivariant matrix Markov semigroup descends to the closed chamber. -/
noncomputable def spectralMatrixSemigroup (Q : MarkovSemigroup (PositiveHermitian N))
    (hQ : ∀ t U H, Q.kernel t (positiveHermitianConjugate U H) =
      (Q.kernel t H).map (positiveHermitianConjugate U)) : MarkovSemigroup (WFin N) where
  kernel t := spectralMatrixKernel (Q.kernel t)
  markov t := by
    let := Q.markov t
    infer_instance
  zero := by
    ext x A hA
    rw [spectralMatrixKernel_apply, Q.zero, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' continuous_positiveHermitianEigenvalues.measurable,
      positiveHermitianEigenvalues_diagonal]
  add s t := by
    let := Q.markov s
    let := Q.markov t
    let e := @positiveHermitianEigenvalues N
    let m := (continuous_positiveHermitianEigenvalues (N := N)).measurable
    ext x A hA
    rw [spectralMatrixKernel_apply, Q.add, Measure.map_apply m hA,
      Kernel.comp_apply' _ _ _ (m hA), Kernel.comp_apply' _ _ _ hA,
      spectralMatrixKernel_apply]
    let g (y : WFin N) := spectralMatrixKernel (Q.kernel t) y A
    have hg : Measurable g := (spectralMatrixKernel (Q.kernel t)).measurable_coe hA
    rw [lintegral_map hg m]
    apply lintegral_congr
    intro H
    change Q.kernel t H (e ⁻¹' A) = (spectralMatrixKernel (Q.kernel t)) (e H) A
    rw [spectralMatrixKernel_apply_of_equivariant (Q.kernel t) (hQ t), Measure.map_apply m hA]

/-- The spectral semigroup has the Feller property by the proper spectral
test pullback on the closed positive chamber. -/
theorem isFeller_spectralMatrixSemigroup (Q : MarkovSemigroup (PositiveHermitian N))
    (hF : IsFeller Q) (hQ : ∀ t U H, Q.kernel t (positiveHermitianConjugate U H) =
      (Q.kernel t H).map (positiveHermitianConjugate U)) :
    IsFeller (spectralMatrixSemigroup Q hQ) :=
  isFeller_of_positiveHermitianEigenvalues Q _ hF
    (fun t x => (spectralMatrixKernel_apply (Q.kernel t) x).symm)

end ISDE.Finite
