import ISDE.Finite.MatrixAffinePositive
import ISDE.Finite.MatrixSpectralC0
import ISDE.Finite.MatrixSpectralSDE
import MatrixBougerol.BrownianCharacterizationAssembly
import MatrixBougerol.BrownianRotationSubstitution
import MatrixBougerol.CharacteristicIncrementLaw
import MatrixBougerol.ContinuousLocalItoLinearity
import MatrixBougerol.ScalarRotationExponential

/-! The actual normalized particle Brownian drivers of the simple positive
matrix spectrum, with the original matrix filtration. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.ScalarRotationExponential
open MatrixBougerol.CharacteristicIncrementLaw

variable {N : ℕ}

/-- The coefficient of each original matrix Brownian motion in a normalized
Brownian driver of a spectral coordinate. -/
noncomputable def matrixNormalizedSpectralNoise (i : Fin N) (u : MatrixDriverIndex N)
    (z : MatrixCoordinates N) : ℝ :=
  matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) z u / matrixCoordinateEigenvalue i z

theorem measurable_matrixNormalizedSpectralNoise (i : Fin N) (u : MatrixDriverIndex N) :
    Measurable (matrixNormalizedSpectralNoise i u) :=
  (measurable_coordinateTestNoise_eigenvalue i u).div (continuous_matrixCoordinateEigenvalue i).measurable

theorem continuousAt_matrixNormalizedSpectralNoise (i : Fin N) (u : MatrixDriverIndex N)
    (z : MatrixCoordinates N) (hz : StrictAnti (matrixCoordinateSpectrum z))
    (hi : matrixCoordinateEigenvalue i z ≠ 0) : ContinuousAt (matrixNormalizedSpectralNoise i u) z :=
  (continuousAt_coordinateTestNoise_eigenvalue z hz i u).div
    (continuous_matrixCoordinateEigenvalue i).continuousAt hi

/-- The rows of the actual rectangular normalized coefficient matrix are
orthonormal, under the precise simple and positive state conditions. -/
theorem matrixNormalizedSpectralNoise_orthonormal (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) (hp : ∀ i, 0 < matrixCoordinateEigenvalue i z)
    (i j : Fin N) :
    (∑ u : MatrixDriverIndex N, matrixNormalizedSpectralNoise i u z * matrixNormalizedSpectralNoise j u z) =
      if i = j then 1 else 0 := by
  unfold matrixNormalizedSpectralNoise
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div, coordinateTestNoise_eigenvalue_covariance z hz i j]
  by_cases h : i = j
  · subst j
    simp [pow_two, (hp i).ne']
  · simp [h]

theorem norm_matrixNormalizedSpectralNoise_le_one (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) (hp : ∀ i, 0 < matrixCoordinateEigenvalue i z)
    (i : Fin N) (u : MatrixDriverIndex N) : ‖matrixNormalizedSpectralNoise i u z‖ ≤ 1 := by
  have h := Finset.single_le_sum (fun v (_ : v ∈ (univ : Finset (MatrixDriverIndex N))) =>
    mul_self_nonneg (matrixNormalizedSpectralNoise i v z)) (mem_univ u)
  rw [matrixNormalizedSpectralNoise_orthonormal z hz hp i i, ite_eq_left rfl] at h
  rw [Real.norm_eq_abs]
  nlinarith only [h, sq_abs (matrixNormalizedSpectralNoise i u z), abs_nonneg (matrixNormalizedSpectralNoise i u z)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
variable {η : ℝ} {H₀ : Hermitian N}

/-- The initial positive definiteness adds time zero to the strict
positive-definiteness event for the genuine matrix process. -/
theorem MatrixSDESolution.ae_positive_spectralCoordinates (X : MatrixSDESolution D η H₀)
    (hPD : (H₀ : ComplexMatrix N).PosDef) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, ∀ i, 0 < matrixCoordinateEigenvalue i (X.X t w) := by
  filter_upwards [X.ae_posDef hPD.posSemidef, X.matrix_initial] with w hp h0
  intro t i
  change 0 < orderedHermitianEigenvalues (X.matrix t w) i
  rcases eq_zero_or_pos t with rfl | ht
  · rw [h0]
    exact (posDef_iff_orderedHermitianEigenvalues_pos H₀).mp hPD i
  · exact (posDef_iff_orderedHermitianEigenvalues_pos _).mp (hp t ht) i

private noncomputable def spectralRotationProcess (X : MatrixSDESolution D η H₀)
    (i : Fin N) (u : MatrixDriverIndex N) (t : ℝ≥0) (w : Ω) : ℝ :=
  matrixNormalizedSpectralNoise i u (X.X t w)

private theorem spectralRotationProcess_adapted (X : MatrixSDESolution D η H₀)
    (i : Fin N) (u : MatrixDriverIndex N) :
    StronglyAdapted D.filtration (spectralRotationProcess X i u) :=
  fun t => ((measurable_matrixNormalizedSpectralNoise i u).comp (X.adapted t).measurable).stronglyMeasurable

private theorem spectralRotationProcess_continuous (X : MatrixSDESolution D η H₀)
    (hPD : (H₀ : ComplexMatrix N).PosDef) (hSimple : StrictAnti (orderedHermitianEigenvalues H₀))
    (i : Fin N) (u : MatrixDriverIndex N) :
    ∀ᵐ w ∂P, Continuous (fun t => spectralRotationProcess X i u t w) := by
  filter_upwards [X.continuous, X.ae_strict_orderedHermitianEigenvalues hSimple,
    X.ae_positive_spectralCoordinates hPD] with w hc hs hp
  apply continuous_iff_continuousAt.mpr
  intro t
  have hct : ContinuousAt (fun r : ℝ≥0 => X.X r w) t := hc.continuousAt
  exact ContinuousAt.comp' (f := fun r : ℝ≥0 => X.X r w)
    (continuousAt_matrixNormalizedSpectralNoise i u _ (hs t) (hp t i).ne') hct

private theorem spectralRotationProcess_bound (X : MatrixSDESolution D η H₀)
    (hPD : (H₀ : ComplexMatrix N).PosDef) (hSimple : StrictAnti (orderedHermitianEigenvalues H₀))
    (i : Fin N) (u : MatrixDriverIndex N) :
    ∀ᵐ w ∂P, ∀ t, ‖spectralRotationProcess X i u t w‖ ≤ 1 := by
  filter_upwards [X.ae_strict_orderedHermitianEigenvalues hSimple,
    X.ae_positive_spectralCoordinates hPD] with w hs hp t
  exact norm_matrixNormalizedSpectralNoise_le_one _ (hs t) (hp t) i u

variable (X : MatrixSDESolution D η H₀)
variable (hPD : (H₀ : ComplexMatrix N).PosDef) (hSimple : StrictAnti (orderedHermitianEigenvalues H₀))

private noncomputable def spectralRotationIntegral (i : Fin N) (u : MatrixDriverIndex N) :
    ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (spectralRotationProcess X i u) (spectralRotationProcess_adapted X i u)
    (spectralRotationProcess_continuous X hPD hSimple i u)

private theorem spectralRotationIntegral_adapted (i : Fin N) (u : MatrixDriverIndex N) :
    StronglyAdapted D.filtration (spectralRotationIntegral X hPD hSimple i u) :=
  (continuousLocalIto_spec (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (spectralRotationProcess X i u) (spectralRotationProcess_adapted X i u)
    (spectralRotationProcess_continuous X hPD hSimple i u)).1

private theorem spectralRotationIntegral_continuous (i : Fin N) (u : MatrixDriverIndex N) :
    ∀ᵐ w ∂P, Continuous (fun t => spectralRotationIntegral X hPD hSimple i u t w) :=
  (continuousLocalIto_spec (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (spectralRotationProcess X i u) (spectralRotationProcess_adapted X i u)
    (spectralRotationProcess_continuous X hPD hSimple i u)).2.1

/-- The literal sum of the normalized canonical matrix integrals for each particle. -/
noncomputable def MatrixSDESolution.spectralBrownianVector (t : ℝ≥0) (w : Ω) (i : Fin N) : ℝ :=
  ∑ u, spectralRotationIntegral X hPD hSimple i u t w

theorem MatrixSDESolution.spectralBrownianVector_spec :
    StronglyAdapted D.filtration (X.spectralBrownianVector hPD hSimple) ∧
    (∀ᵐ w ∂P, Continuous (fun t => X.spectralBrownianVector hPD hSimple t w)) ∧
    X.spectralBrownianVector hPD hSimple 0 =ᵐ[P] 0 := by
  constructor
  · intro t
    have h (i : Fin N) : StronglyMeasurable[D.filtration t] (fun w => X.spectralBrownianVector hPD hSimple t w i) :=
      Finset.stronglyMeasurable_fun_sum _ (fun u _ => spectralRotationIntegral_adapted X hPD hSimple i u t)
    let : MeasurableSpace Ω := D.filtration t
    exact (Measurable.of_eval fun i => (h i).measurable).stronglyMeasurable
  constructor
  · filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (spectralRotationIntegral_continuous X hPD hSimple i)]
      with w hc
    exact continuous_pi fun i => continuous_finsetSum _ fun u _ => hc i u
  · have h0 (i : Fin N) (u : MatrixDriverIndex N) : spectralRotationIntegral X hPD hSimple i u 0 =ᵐ[P] 0 :=
      continuousLocalIto_zero_time (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        (spectralRotationProcess X i u) (spectralRotationProcess_adapted X i u)
        (spectralRotationProcess_continuous X hPD hSimple i u)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h0 i)] with w hw
    funext i
    simp [MatrixSDESolution.spectralBrownianVector, hw]

private noncomputable def spectralProjection (θ : Fin N → ℝ) : ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess θ (fun i t w => X.spectralBrownianVector hPD hSimple t w i)

private theorem spectralProjection_adapted (θ : Fin N → ℝ) :
    StronglyAdapted D.filtration (spectralProjection X hPD hSimple θ) :=
  finiteLinearProcess_adapted D.filtration θ _
    (fun i t => (continuous_apply i).comp_stronglyMeasurable ((X.spectralBrownianVector_spec hPD hSimple).1 t))

private theorem spectralProjection_continuous (θ : Fin N → ℝ) :
    ∀ᵐ w ∂P, Continuous (fun t => spectralProjection X hPD hSimple θ t w) :=
  finiteLinearProcess_continuous θ _ (fun i =>
    (X.spectralBrownianVector_spec hPD hSimple).2.1.mono fun _ hc => (continuous_apply i).comp hc)

private theorem spectralProjection_zero (θ : Fin N → ℝ) :
    spectralProjection X hPD hSimple θ 0 =ᵐ[P] 0 := by
  filter_upwards [(X.spectralBrownianVector_spec hPD hSimple).2.2] with w hw
  simp [spectralProjection, finiteLinearProcess, hw]

private noncomputable def spectralProjectionCoeff (θ : Fin N → ℝ) (u : MatrixDriverIndex N) :
    ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess θ (fun i => spectralRotationProcess X i u)

private theorem spectralProjectionCoeff_adapted (θ : Fin N → ℝ) (u : MatrixDriverIndex N) :
    StronglyAdapted D.filtration (spectralProjectionCoeff X θ u) :=
  finiteLinearProcess_adapted D.filtration θ _ (fun i => spectralRotationProcess_adapted X i u)

include hPD hSimple in
private theorem spectralProjectionCoeff_continuous (θ : Fin N → ℝ) (u : MatrixDriverIndex N) :
    ∀ᵐ w ∂P, Continuous (fun t => spectralProjectionCoeff X θ u t w) :=
  finiteLinearProcess_continuous θ _ (fun i => spectralRotationProcess_continuous X hPD hSimple i u)

include hPD hSimple in
private theorem spectralProjectionCoeff_bound (θ : Fin N → ℝ) (u : MatrixDriverIndex N) :
    ∀ᵐ w ∂P, ∀ t, ‖spectralProjectionCoeff X θ u t w‖ ≤ ∑ i, ‖θ i‖ := by
  filter_upwards [ae_all_iff.mpr fun i => spectralRotationProcess_bound X hPD hSimple i u] with w hw t
  change ‖∑ i, θ i * spectralRotationProcess X i u t w‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left (hw i t) (norm_nonneg (θ i))

include hPD hSimple in
private theorem spectralProjectionCoeff_energy (θ : Fin N → ℝ) :
    ∀ᵐ w ∂P, ∀ t, (∑ u, (spectralProjectionCoeff X θ u t w) ^ 2) = ∑ i, θ i ^ 2 := by
  filter_upwards [X.ae_strict_orderedHermitianEigenvalues hSimple,
    X.ae_positive_spectralCoordinates hPD] with w hs hp t
  let K (i : Fin N) (u : MatrixDriverIndex N) := matrixNormalizedSpectralNoise i u (X.X t w)
  have hK (i j : Fin N) : (∑ u, K i u * K j u) = if i = j then 1 else 0 :=
    matrixNormalizedSpectralNoise_orthonormal _ (hs t) (hp t) i j
  change (∑ u, (∑ i, θ i * K i u) ^ 2) = _
  calc
    _ = ∑ u, ∑ i, ∑ j, (θ i * K i u) * (θ j * K j u) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ u, (θ i * K i u) * (θ j * K j u) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (θ i * θ j) * (if i = j then 1 else 0) := by
      simp_rw [mul_mul_mul_comm (θ _) _ (θ _), ← Finset.mul_sum, hK]
    _ = _ := by simp [mul_ite, pow_two]

private theorem spectralProjection_canonical_residual (θ : Fin N → ℝ) (T : ℝ≥0) :
    (fun w => spectralProjection X hPD hSimple θ T w - spectralProjection X hPD hSimple θ 0 w) =ᵐ[P]
      fun w => ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        (spectralProjectionCoeff X θ u) (spectralProjectionCoeff_adapted X θ u)
        (spectralProjectionCoeff_continuous X hPD hSimple θ u) T w := by
  have hlin (u : MatrixDriverIndex N) := continuousLocalIto_finite_linear
    (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    θ (fun i => spectralRotationProcess X i u) (fun i => spectralRotationProcess_adapted X i u)
      (fun i => spectralRotationProcess_continuous X hPD hSimple i u)
  filter_upwards [spectralProjection_zero X hPD hSimple θ, ae_all_iff.mpr hlin] with w h0 hl
  change spectralProjection X hPD hSimple θ 0 w = 0 at h0
  rw [h0, sub_zero]
  simp only [spectralProjection, finiteLinearProcess, MatrixSDESolution.spectralBrownianVector, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact (hl u T).symm

private theorem spectralProjection_trig_martingales (θ : Fin N → ℝ) (v : ℝ) :
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (v ^ 2 * (∑ i, θ i ^ 2) * (t : ℝ) / 2) * Real.cos (v * spectralProjection X hPD hSimple θ t w))
      D.filtration P ∧
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (v ^ 2 * (∑ i, θ i ^ 2) * (t : ℝ) / 2) * Real.sin (v * spectralProjection X hPD hSimple θ t w))
      D.filtration P := by
  let ψ (i : Fin N) := v * θ i
  let C : ℝ≥0 := ⟨∑ i, ‖ψ i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
  have hGram := spectralProjectionCoeff_energy X hPD hSimple ψ
  have hM := cos_sin_exponential_martingales D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    (spectralProjection X hPD hSimple ψ) (spectralProjection_adapted X hPD hSimple ψ)
    (spectralProjection_continuous X hPD hSimple ψ) (spectralProjectionCoeff X ψ)
    (spectralProjectionCoeff_adapted X ψ) (spectralProjectionCoeff_continuous X hPD hSimple ψ)
    (fun _ => C) (spectralProjectionCoeff_bound X hPD hSimple ψ)
    (spectralProjection_canonical_residual X hPD hSimple ψ)
    (spectralProjection_zero X hPD hSimple ψ) (∑ i, ψ i ^ 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _) hGram
  have hscale (t : ℝ≥0) (w : Ω) :
      spectralProjection X hPD hSimple ψ t w = v * spectralProjection X hPD hSimple θ t w := by
    simp only [spectralProjection, finiteLinearProcess, ψ, Finset.mul_sum, mul_assoc]
  have hQ : (∑ i, ψ i ^ 2) = v ^ 2 * (∑ i, θ i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [ψ, mul_pow]
  have he (G : ℝ → ℝ) :
      (fun (t : ℝ≥0) w => Real.exp ((∑ i, ψ i ^ 2) / 2 * (t : ℝ)) *
        G (spectralProjection X hPD hSimple ψ t w)) =
      (fun (t : ℝ≥0) w => Real.exp (v ^ 2 * (∑ i, θ i ^ 2) * (t : ℝ) / 2) *
        G (v * spectralProjection X hPD hSimple θ t w)) := by
    funext t w
    rw [hscale, hQ]
    congr 2
    ring
  rw [← he Real.cos, ← he Real.sin]
  exact ⟨hM.1, hM.2.1⟩

private theorem spectralProjection_map_restrict (θ : Fin N → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (P.restrict A).map (fun w => ∑ i, θ i *
      (X.spectralBrownianVector hPD hSimple t w i - X.spectralBrownianVector hPD hSimple s w i)) =
      P A • gaussianReal 0 ((t - s) * (∑ i, θ i ^ 2).toNNReal) := by
  let q := (∑ i, θ i ^ 2).toNNReal
  have hq : (q : ℝ) = ∑ i, θ i ^ 2 := Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h := map_restrict_increment_of_trig_martingales D.filtration (spectralProjection X hPD hSimple θ)
    (spectralProjection_adapted X hPD hSimple θ) q
    (fun v => by rw [hq]; exact (spectralProjection_trig_martingales X hPD hSimple θ v).1)
    (fun v => by rw [hq]; exact (spectralProjection_trig_martingales X hPD hSimple θ v).2) hst A hA
  have he : (fun w => spectralProjection X hPD hSimple θ t w - spectralProjection X hPD hSimple θ s w) =
      (fun w => ∑ i, θ i *
        (X.spectralBrownianVector hPD hSimple t w i - X.spectralBrownianVector hPD hSimple s w i)) := by
    funext w
    simp [spectralProjection, finiteLinearProcess, mul_sub, Finset.sum_sub_distrib]
  rw [he, mul_comm q] at h
  exact h

/-- The full normalized vector increment has product Gaussian law and is
independent of the entire original matrix filtration at the earlier time. -/
theorem MatrixSDESolution.spectralBrownian_increment_law_and_indep {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w => X.spectralBrownianVector hPD hSimple t w - X.spectralBrownianVector hPD hSimple s w)
      (Measure.pi (fun _ : Fin N => gaussianReal 0 (t - s))) P ∧
    Indep (MeasurableSpace.comap
      (fun w => X.spectralBrownianVector hPD hSimple t w - X.spectralBrownianVector hPD hSimple s w)
      inferInstance) (D.filtration s) P := by
  have ha := (X.spectralBrownianVector_spec hPD hSimple).1
  exact gaussianLaw_and_indep_of_projection_event_laws (D.filtration s) (D.filtration.le s) _
    (((ha t).mono (D.filtration.le t)).sub ((ha s).mono (D.filtration.le s))).measurable (t - s)
    (fun θ A hA => spectralProjection_map_restrict X hPD hSimple θ hst A hA)

/-- The actual normalized drivers form a jointly Gaussian family of standard
Brownian motions with mutual independence of their full paths. -/
theorem MatrixSDESolution.spectralBrownian_family :
    IsGaussianProcess (fun p : Σ _ : Fin N, ℝ≥0 => fun w =>
      X.spectralBrownianVector hPD hSimple p.2 w p.1) P ∧
    (∀ i, IsBrownianReal (fun t w => X.spectralBrownianVector hPD hSimple t w i) P) ∧
    iIndepFun (fun i w t => X.spectralBrownianVector hPD hSimple t w i) P := by
  obtain ⟨ha, hc, h0⟩ := X.spectralBrownianVector_spec hPD hSimple
  exact brownian_family_of_gaussian_increments D.filtration _ ha hc h0
    (fun s t hst => (X.spectralBrownian_increment_law_and_indep hPD hSimple hst).1)
    (fun s t hst => (X.spectralBrownian_increment_law_and_indep hPD hSimple hst).2)

/-- The normalized particle Brownian basis on the literal original filtration. -/
noncomputable def MatrixSDESolution.spectralBrownianBasis : SourceBrownianBasis N Ω P where
  B := fun i t w => X.spectralBrownianVector hPD hSimple t w i
  brownian := (X.spectralBrownian_family hPD hSimple).2.1
  filtration := D.filtration
  adapted := fun i t => (continuous_apply i).comp_stronglyMeasurable
    ((X.spectralBrownianVector_spec hPD hSimple).1 t)
  independent := fun i s t hst => by
    let f (w : Ω) := X.spectralBrownianVector hPD hSimple t w - X.spectralBrownianVector hPD hSimple s w
    have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
    exact indep_of_indep_of_le_left (X.spectralBrownian_increment_law_and_indep hPD hSimple hst).2
      ((measurable_pi_apply i).comp hf).comap_le
  cross := fun i j hij s t _ =>
    (((X.spectralBrownian_family hPD hSimple).2.2).comp
      (fun _ (p : ℝ≥0 → ℝ) => p t - p s)
      (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))).indepFun hij
  joint := fun i j _ s t hst => by
    let f (w : Ω) := X.spectralBrownianVector hPD hSimple t w - X.spectralBrownianVector hPD hSimple s w
    have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
    exact indep_of_indep_of_le_left (X.spectralBrownian_increment_law_and_indep hPD hSimple hst).2
      (((measurable_pi_apply i).prodMk (measurable_pi_apply j)).comp hf).comap_le

@[simp] theorem MatrixSDESolution.spectralBrownianBasis_filtration :
    (X.spectralBrownianBasis hPD hSimple).filtration = D.filtration := rfl

/-- The i-th eigenvalue's integral against one original matrix driver. -/
noncomputable def MatrixSDESolution.spectralOriginalNoiseIntegral
    (i : Fin N) (u : MatrixDriverIndex N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (X.eigenvalueNoise i u) (X.eigenvalueNoise_adapted i u) (X.eigenvalueNoise_continuous hSimple i u)

/-- The scalar particle integral with coefficient equal to its current
eigenvalue, using the actual normalized Brownian driver. -/
noncomputable def MatrixSDESolution.spectralBrownianNoiseIntegral (i : Fin N) : ℝ≥0 → Ω → ℝ :=
  let S := X.spectralBrownianBasis hPD hSimple
  continuousLocalIto (S.brownian i) S.filtration (S.adapted i) (S.independent i)
    (fun t w => matrixCoordinateEigenvalue i (X.X t w))
    (fun t => (continuous_matrixCoordinateEigenvalue i).comp_stronglyMeasurable (X.adapted t))
    (X.continuous.mono fun _ hc => (continuous_matrixCoordinateEigenvalue i).comp hc)

set_option maxHeartbeats 1000000 in
/-- The normalized scalar Itô integral is exactly the sum of the original
matrix-driver Itô integrals for this eigenvalue. The equality holds at all
times and for every particle on one event of full measure. -/
theorem MatrixSDESolution.spectralBrownian_integral_substitution :
    ∀ᵐ w ∂P, ∀ (T : ℝ≥0) (i : Fin N),
      X.spectralBrownianNoiseIntegral hPD hSimple i T w =
        ∑ u : MatrixDriverIndex N, X.spectralOriginalNoiseIntegral hSimple i u T w := by
  let S := X.spectralBrownianBasis hPD hSimple
  have hEach (i : Fin N) : ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      X.spectralBrownianNoiseIntegral hPD hSimple i T w =
        ∑ u : MatrixDriverIndex N, X.spectralOriginalNoiseIntegral hSimple i u T w := by
    let F (t : ℝ≥0) (w : Ω) := matrixCoordinateEigenvalue i (X.X t w)
    have hFa : StronglyAdapted D.filtration F := fun t =>
      (continuous_matrixCoordinateEigenvalue i).comp_stronglyMeasurable (X.adapted t)
    have hFc : ∀ᵐ w ∂P, Continuous (fun t => F t w) :=
      X.continuous.mono fun _ hc => (continuous_matrixCoordinateEigenvalue i).comp hc
    let K (u : MatrixDriverIndex N) := spectralRotationProcess X i u
    have hKa (u : MatrixDriverIndex N) : StronglyAdapted D.filtration (K u) :=
      spectralRotationProcess_adapted X i u
    have hKc (u : MatrixDriverIndex N) : ∀ᵐ w ∂P, Continuous (fun t => K u t w) :=
      spectralRotationProcess_continuous X hPD hSimple i u
    have hGI (T : ℝ≥0) : (fun w => S.B i T w - S.B i 0 w) =ᵐ[P] fun w =>
        ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (K u) (hKa u) (hKc u) T w := by
      filter_upwards [(X.spectralBrownianVector_spec hPD hSimple).2.2] with w hw
      change X.spectralBrownianVector hPD hSimple T w i - X.spectralBrownianVector hPD hSimple 0 w i = _
      rw [hw]
      simp only [Pi.zero_apply, sub_zero]
      rfl
    have hsub := MatrixBougerol.BrownianRotationSubstitution.integral_substitution
      D.B D.brownian D.filtration D.adapted D.independent
      (S.B i) (S.brownian i) (S.adapted i) (S.independent i)
      K hKa hKc (fun _ => 1) (spectralRotationProcess_bound X hPD hSimple i) hGI F hFa hFc
    have hcanon (u : MatrixDriverIndex N) :=
      MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_indistinguishable
        (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        (fun t w => F t w * K u t w)
        (X.eigenvalueNoise i u)
        (fun t => (hFa t).mul (hKa u t)) (X.eigenvalueNoise_adapted i u)
        ((hFc.and (hKc u)).mono fun _ h => h.1.mul h.2) (X.eigenvalueNoise_continuous hSimple i u)
        (by
          filter_upwards [X.ae_positive_spectralCoordinates hPD] with w hp t
          change F t w * (X.eigenvalueNoise i u t w / F t w) = X.eigenvalueNoise i u t w
          have hn : F t w ≠ 0 := (hp t i).ne'
          field_simp [hn])
    filter_upwards [hsub, ae_all_iff.mpr hcanon] with w hs hc T
    exact (hs T).trans (Finset.sum_congr rfl fun u _ => hc u T)
  filter_upwards [ae_all_iff.mpr hEach] with w hw T i
  exact hw i T

end ISDE.Finite
