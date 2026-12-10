module

public import GLNSpde.Finite.MatrixGLSpectralChartStratumBrownian
public import GLNSpde.Finite.MatrixGLSpectralChartNoiseIntegral
public import GLNSpde.Finite.MatrixGLSpectralChartRotationIntegral

/-! Exact local substitution of the constructed spectral Brownian drivers
into the actual Gram spectral Itô equation. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The original unscaled spectral diffusion amplitude, continuously frozen
at the finite chart exit. The source one-quarter time change is not applied
in this definition. -/
noncomputable def spectralChartStratumStoppedAmplitude {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (i : Fin n) :
    Process Ω ℝ :=
  fun t ω => 2*(glMatrix_sortedGram (spectralChartStratumStoppedMatrix M m T t ω)).1 i

private theorem continuous_spectralChartStratumAmplitudeMap {n : ℕ} (i : Fin n) :
    Continuous (fun M : ComplexMatrix n => 2*(glMatrix_sortedGram M).1 i) :=
  ((continuous_apply i).comp (continuous_subtype_val.comp continuous_glMatrix_sortedGram)).const_mul 2

theorem spectralChartStratumStoppedAmplitude_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (m : ℕ) (T : Time) (i : Fin n) :
    StronglyAdapted F (spectralChartStratumStoppedAmplitude M m T i) := fun t =>
  (continuous_spectralChartStratumAmplitudeMap i).comp_stronglyMeasurable
    (spectralChartStratumStoppedMatrix_adapted F M hMa hMc m T t)

theorem spectralChartStratumStoppedAmplitude_continuous {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (i : Fin n)
    (ω : Ω) (hM : Continuous (fun t => M t ω)) :
    Continuous (fun t => spectralChartStratumStoppedAmplitude M m T i t ω) :=
  (continuous_spectralChartStratumAmplitudeMap i).comp (spectralChartStratumStoppedMatrix_continuous M m T ω hM)

/-- Exact factorization of the actual spectral gradient coefficient on the
live chart prefix, proved from local derivative equality and positivity. -/
theorem glGramNoiseCoefficient_eq_stratumProduct_onPrefix {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (ω : Ω) (hM : Continuous (fun t => M t ω)) (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (t : Time) (ht : t ≤ spectralChartStratumExit M m T ω) (i : Fin n) (a : MatrixDriver n) :
    glGramNoiseCoefficient M (g i) a t ω =
      spectralChartStratumStoppedAmplitude M m T i t ω * spectralChartStratumStoppedNoise M m T g ε i a t ω := by
  have hc := hchart _ (spectralChartStratumExit_prefix M m T ω hM hzero t ht)
  have hval := spectralChart_cutoff_value (M t ω) i (spectralChartEigenvalue i) Filter.EventuallyEq.rfl
  have hpos : 0 < (glMatrix_sortedGram (M t ω)).1 i := (hε i).trans_le (hval ▸ (hc.2 i).1)
  rw [glGramNoiseCoefficient_eq_fderiv,
    spectralChartStratumStoppedNoise_eq_onPrefix M m T g ε hchart ω hM hzero t ht i a]
  change fderiv ℝ (g i) _ _ = 2*(glMatrix_sortedGram (M (min t _) ω)).1 i * _
  have hd : fderiv ℝ (g i) (coordinatesOfMatrix (glLeftGram (M t ω))) =
      fderiv ℝ (spectralChartEigenvalue i) (coordinatesOfMatrix (glLeftGram (M t ω))) :=
    (hc.2 i).2.fderiv_eq
  rw [min_eq_left ht, hd]
  unfold spectralChartNoiseCoefficient
  field_simp

section Source

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (m : ℕ) (T : Time)
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (hchart : ∀ w ∈ spectralChartCompactStratum n m,
      Function.Injective (fun j => spectralChartEigenvalue j w) ∧
        ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i)
    (hzero : ∀ᵐ ω ∂P, glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)

/-- Genuine canonical integral of the original `2*x_i` amplitude against
the constructed actual normalized Brownian coordinate, in the original
matrix filtration. -/
noncomputable def spectralChartStratumBrownianIntegral (i : Fin n) : Process Ω ℝ :=
  SpectralChartRotation.integral B hB F hBa hind (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)) hcross hjoint
    (hzero.mono fun ω h0 t i j => spectralChartStratumStoppedNoise_rowGram M m T g ε hε hchart ω (hMc ω) h0 t i j)
    i (spectralChartStratumStoppedAmplitude M m T i)
    (spectralChartStratumStoppedAmplitude_adapted F M hMa hMc m T i)
    (Filter.Eventually.of_forall fun ω => spectralChartStratumStoppedAmplitude_continuous M m T i ω (hMc ω))

/-- Actual same-filtration Brownian substitution, simultaneously at every
time. All Brownian-law and orthonormality obligations are proved upstream. -/
theorem spectralChartStratumBrownianIntegral_substitution (i : Fin n) :
    ∀ᵐ ω ∂P, ∀ S,
      spectralChartStratumBrownianIntegral B hB F hBa hind M hMa hMc m T g hg ε hε hcross hjoint hchart hzero i S ω =
      ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a)
        (fun t ω => spectralChartStratumStoppedAmplitude M m T i t ω * spectralChartStratumStoppedNoise M m T g ε i a t ω)
        (fun t => (spectralChartStratumStoppedAmplitude_adapted F M hMa hMc m T i t).mul
          (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε i a t))
        (Filter.Eventually.of_forall fun ω =>
          (spectralChartStratumStoppedAmplitude_continuous M m T i ω (hMc ω)).mul
            (spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω))) S ω :=
  SpectralChartRotation.integral_substitution B hB F hBa hind (spectralChartStratumStoppedNoise M m T g ε)
    (spectralChartStratumStoppedNoise_adapted F M hMa hMc m T g hg ε hε)
    (fun i a => Filter.Eventually.of_forall fun ω =>
      spectralChartStratumStoppedNoise_continuous M m T g hg ε hε i a ω (hMc ω)) hcross hjoint
    (hzero.mono fun ω h0 t i j => spectralChartStratumStoppedNoise_rowGram M m T g ε hε hchart ω (hMc ω) h0 t i j)
    i (spectralChartStratumStoppedAmplitude M m T i)
    (spectralChartStratumStoppedAmplitude_adapted F M hMa hMc m T i)
    (Filter.Eventually.of_forall fun ω => spectralChartStratumStoppedAmplitude_continuous M m T i ω (hMc ω))

end Source

end GLNSpde
