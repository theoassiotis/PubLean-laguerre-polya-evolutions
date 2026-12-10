module

public import OV.MatrixOrbital
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Finite invariant Hermitian laws are determined by their spectral laws

The proof averages over the compact unitary group. No measurable choice of an
eigenbasis, simple-spectrum assumption, or orbital classification input is used.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set

namespace OV.MatrixModel

/-- Invariance under every deterministic unitary conjugation. -/
def UnitarilyInvariant {N : ℕ} (μ : Measure (Hermitian N)) : Prop :=
  ∀ U : UnitaryMatrix N, μ.map (conjugate U) = μ

theorem haar_conjugate_eq_orbital {N : ℕ} (A : Hermitian N) :
    (unitaryHaar N).map (fun U => conjugate U A) = matrixOrbitalKernel N (eigenvalues A) := by
  obtain ⟨V, hV⟩ := (eigenvalues_eq_iff_conjugate (diagonal (eigenvalues A)) A).mp
    (eigenvalues_diagonal _)
  rw [← hV, matrixOrbitalKernel_apply]
  have hm : Measurable (fun U : UnitaryMatrix N => conjugate U (diagonal (eigenvalues A))) :=
    ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
  have he : (fun U : UnitaryMatrix N => conjugate U (conjugate V (diagonal (eigenvalues A)))) =
      (fun U => conjugate U (diagonal (eigenvalues A))) ∘ (fun U => U * V) := by
    funext U
    exact (conjugate_mul U V _).symm
  rw [he, ← Measure.map_map hm (measurable_mul_const V), map_mul_right_eq_self]
  simp only [eigenvalues_conjugate, eigenvalues_diagonal]

/-- The spectral marginal recovers an invariant finite matrix law by Haar mixing. -/
theorem invariant_eq_spectral_mixture {N : ℕ} (μ : Measure (Hermitian N))
    [IsProbabilityMeasure μ] (hμ : UnitarilyInvariant μ) :
    matrixOrbitalKernel N ∘ₘ (μ.map eigenvalues) = μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_eigenvalues N)]
  have hm : Measurable (fun p : Hermitian N × UnitaryMatrix N => conjugate p.2 p.1) :=
    ((continuous_conjugate N).comp continuous_swap).measurable
  have hpre := hm hs
  calc
    _ = ∫⁻ A, (unitaryHaar N) ((fun U => conjugate U A) ⁻¹' s) ∂μ := by
      apply lintegral_congr
      intro A
      rw [← haar_conjugate_eq_orbital A, Measure.map_apply _ hs]
      exact ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
    _ = (μ.prod (unitaryHaar N)) ((fun p => conjugate p.2 p.1) ⁻¹' s) :=
      (Measure.prod_apply hpre).symm
    _ = ∫⁻ U, μ ((conjugate U) ⁻¹' s) ∂(unitaryHaar N) := Measure.prod_apply_symm hpre
    _ = ∫⁻ _ : UnitaryMatrix N, μ s ∂(unitaryHaar N) := by
      apply lintegral_congr
      intro U
      have hc : Measurable (conjugate U) :=
        ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
      rw [← Measure.map_apply hc hs, hμ U]
    _ = μ s := by simp

/-- Repeated eigenvalues cause no exception to uniqueness. -/
theorem invariant_eq_of_spectral_law_eq {N : ℕ} (μ ν : Measure (Hermitian N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnitarilyInvariant μ) (hν : UnitarilyInvariant ν)
    (h : μ.map eigenvalues = ν.map eigenvalues) : μ = ν := by
  rw [← invariant_eq_spectral_mixture μ hμ, ← invariant_eq_spectral_mixture ν hν, h]

theorem spectral_mixture_invariant {N : ℕ} (ν : Measure (Tuple N)) :
    UnitarilyInvariant (matrixOrbitalKernel N ∘ₘ ν) := by
  intro U
  have hc : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_comp _ _ hc]
  congr 1
  ext x : 1
  rw [Kernel.map_apply _ hc, matrixOrbitalKernel_invariant]

theorem spectral_mixture_spectrum {N : ℕ} (ν : Measure (Tuple N)) :
    (matrixOrbitalKernel N ∘ₘ ν).map eigenvalues = ν := by
  rw [Measure.map_comp _ _ (measurable_eigenvalues N)]
  have he : (matrixOrbitalKernel N).map eigenvalues = Kernel.id := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_eigenvalues N), matrixOrbitalKernel_spectrum,
      Kernel.id_apply]
  rw [he, Measure.id_comp]

/-- All spectral probability laws have an invariant Hermitian realisation. -/
noncomputable def spectralMixture {N : ℕ} (ν : ProbabilityMeasure (Tuple N)) :
    ProbabilityMeasure (Hermitian N) :=
  ⟨matrixOrbitalKernel N ∘ₘ (ν : Measure (Tuple N)), inferInstance⟩

/-- The finite-dimensional invariant-matrix/spectral-law bijection. -/
noncomputable def invariantSpectralEquiv (N : ℕ) :
    {μ : ProbabilityMeasure (Hermitian N) // UnitarilyInvariant (μ : Measure (Hermitian N))} ≃
      ProbabilityMeasure (Tuple N) where
  toFun μ := μ.val.map eigenvalues
  invFun ν := ⟨spectralMixture ν, spectral_mixture_invariant _⟩
  left_inv μ := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    exact invariant_eq_spectral_mixture (μ.val : Measure (Hermitian N)) μ.property
  right_inv ν := by
    apply ProbabilityMeasure.toMeasure_injective
    exact spectral_mixture_spectrum (ν : Measure (Tuple N))

end OV.MatrixModel
