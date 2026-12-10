import ISDE.Finite.MatrixAffinePositive
import ISDE.Finite.MatrixC2Ito
import ISDE.Finite.MatrixSpectralC0
import ISDE.StateTopology
import MatrixBougerol.ContinuousFiniteDriverStateCovariation

/-! The normalized trace of the actual matrix diffusion (74) in
arXiv:2408.00717v2, including its enhanced-state embedding. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

private noncomputable def scaledMatrixTraceCLM (N : ℕ) : Hermitian N →L[ℝ] ℝ :=
  ((N : ℝ)⁻¹ • (Complex.reLm.comp ((traceLinearMap (Fin N) ℝ ℂ).comp
    (selfAdjoint.submodule ℝ (ComplexMatrix N)).subtype))).toContinuousLinearMap

/-- The real trace divided by the matrix dimension, in the scale of (41). -/
noncomputable def scaledMatrixTrace {N : ℕ} (H : Hermitian N) : ℝ :=
  (trace (H : ComplexMatrix N)).re / (N : ℝ)

private theorem scaledMatrixTraceCLM_apply {N : ℕ} (H : Hermitian N) :
    scaledMatrixTraceCLM N H = scaledMatrixTrace H := by
  change (N : ℝ)⁻¹ * (trace (H : ComplexMatrix N)).re = _
  rw [scaledMatrixTrace, div_eq_mul_inv, mul_comm]

theorem continuous_scaledMatrixTrace {N : ℕ} : Continuous (@scaledMatrixTrace N) := by
  rw [← show ⇑(scaledMatrixTraceCLM N) = @scaledMatrixTrace N from funext scaledMatrixTraceCLM_apply]
  exact (scaledMatrixTraceCLM N).continuous

private theorem trace_unitary_conjugation {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : ComplexMatrix N) : trace ((U : ComplexMatrix N) * A * star (U : ComplexMatrix N)) = trace A := by
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- The normalization in (41) divides the sum of the finite eigenvalues once. -/
theorem scaledMatrixTrace_eq_eigenvalueSum {N : ℕ} (H : Hermitian N) :
    scaledMatrixTrace H = (∑ i, orderedHermitianEigenvalues H i) / (N : ℝ) := by
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  have h := congrArg (fun K : Hermitian N => trace (K : ComplexMatrix N)) hU
  rw [CauchyMoments.hermitianConjugate_coe, trace_unitary_conjugation] at h
  rw [scaledMatrixTrace, h]
  simp [CauchyMoments.hermitianDiagonal, Complex.re_sum]

theorem scaledMatrixTrace_nonneg {N : ℕ} (H : Hermitian N) (hH : (H : ComplexMatrix N).PosSemidef) :
    0 ≤ scaledMatrixTrace H := by
  rw [scaledMatrixTrace_eq_eigenvalueSum]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    (posSemidef_iff_orderedHermitianEigenvalues_nonneg H).mp hH i) (Nat.cast_nonneg _)

theorem scaledMatrixTrace_eq_gamma_embedUnscaled {N : ℕ} (H : PositiveHermitian N) :
    scaledMatrixTrace H.val = (gamma (embedUnscaled (positiveHermitianEigenvalues H)) : ℝ) := by
  rw [gamma_embedUnscaled, scaledMatrixTrace_eq_eigenvalueSum]
  rfl

/-- The exact drift of the normalized trace under (74). -/
theorem scaledMatrixTrace_drift {N : ℕ} (hN : 0 < N) (η : ℝ) (H : Hermitian N) :
    scaledMatrixTrace (matrixDrift η H) = 1 / 2 - η * scaledMatrixTrace H / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [scaledMatrixTrace, matrixDrift_coe, trace_add, trace_smul,
    Complex.add_re, Complex.smul_re, trace_one, Fintype.card_fin, Complex.natCast_re]
  field_simp
  ring

/-- The normalized trace diffusion coefficient for one original real driver. -/
noncomputable def matrixScaledTraceNoise {N : ℕ} (H : Hermitian N) (u : MatrixDriver N) : ℝ :=
  (trace (matrixDirection u * (H : ComplexMatrix N))).re / (N : ℝ)

theorem scaledMatrixTrace_noise {N : ℕ} (H : Hermitian N) (u : MatrixDriver N) :
    scaledMatrixTrace (matrixNoiseLinear (matrixDirection u) H) = matrixScaledTraceNoise H u := by
  have hAdj : (matrixDirection u * (H : ComplexMatrix N))ᴴ = (H : ComplexMatrix N) * (matrixDirection u)ᴴ := by
    rw [conjTranspose_mul, (CauchyMoments.HermitianMatrix.isHermitian H).eq]
  rw [scaledMatrixTrace, matrixNoiseLinear_coe, trace_smul, trace_add,
    ← hAdj, trace_conjTranspose]
  simp only [matrixScaledTraceNoise, Complex.smul_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  congr 1
  ring

private theorem trace_mul_self_re_eq_eigenvalueSum {N : ℕ} (H : Hermitian N) :
    (trace ((H : ComplexMatrix N) * (H : ComplexMatrix N))).re =
      ∑ i, (orderedHermitianEigenvalues H i) ^ 2 := by
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let A := (H : ComplexMatrix N)
  let V := (U : ComplexMatrix N)
  let eigen := orderedHermitianEigenvalues H
  have hD : V * A * star V = diagonal (fun i => (eigen i : ℂ)) :=
    congrArg (fun K : Hermitian N => (K : ComplexMatrix N)) hU
  have hDD : (V * A * star V) * (V * A * star V) = V * (A * A) * star V := by
    calc
      _ = V * A * (star V * V) * A * star V := by simp only [mul_assoc]
      _ = _ := by rw [show star V * V = 1 from Unitary.coe_star_mul_self U, mul_one, mul_assoc V]
  have hTrace := trace_unitary_conjugation U (A * A)
  change trace (V * (A * A) * star V) = trace (A * A) at hTrace
  change (trace (A * A)).re = _
  rw [← hTrace, ← hDD, hD, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp only [eigen, ← Complex.ofReal_mul, Complex.ofReal_re, pow_two]

private theorem trace_square_eq_sum_direction_re_sq {N : ℕ} (H : Hermitian N) :
    (trace ((H : ComplexMatrix N) * (H : ComplexMatrix N))).re =
      ∑ u : MatrixDriver N, (trace (matrixDirection u * (H : ComplexMatrix N))).re ^ 2 := by
  let A := (H : ComplexMatrix N)
  change (trace (A * A)).re = _
  conv_lhs => simp only [trace, Complex.re_sum, Matrix.mul_apply, diag_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hA : A i j = star (A j i) := ((CauchyMoments.HermitianMatrix.isHermitian H).apply i j).symm
  have hDir (ε : Bool) : trace (matrixDirection (i, j, ε) * A) =
      (if ε then Complex.I else 1) * A j i := by
    simp [MatrixBougerol.NoiseAlgebra.direction, trace_single_mul]
  rw [hA, hDir, hDir]
  simp [Complex.mul_re, pow_two, add_comm]

/-- The instantaneous quadratic variation of the trace noise is the sum
of squares of all eigenvalues, divided by the square of the dimension. -/
theorem matrixScaledTraceNoise_sum_sq {N : ℕ} (H : Hermitian N) :
    (∑ u : MatrixDriver N, matrixScaledTraceNoise H u ^ 2) =
      (∑ i, (orderedHermitianEigenvalues H i) ^ 2) / (N : ℝ) ^ 2 := by
  simp only [matrixScaledTraceNoise, div_pow, ← Finset.sum_div,
    ← trace_square_eq_sum_direction_re_sq, trace_mul_self_re_eq_eigenvalueSum]

theorem matrixScaledTraceNoise_sum_sq_le {N : ℕ} (H : Hermitian N)
    (hH : (H : ComplexMatrix N).PosSemidef) :
    (∑ u : MatrixDriver N, matrixScaledTraceNoise H u ^ 2) ≤ scaledMatrixTrace H ^ 2 := by
  rw [matrixScaledTraceNoise_sum_sq, scaledMatrixTrace_eq_eigenvalueSum, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sum_sq_le_sq_sum_of_nonneg fun i _ =>
    (posSemidef_iff_orderedHermitianEigenvalues_nonneg H).mp hH i

theorem matrixScaledTraceNoise_norm_le {N : ℕ} (H : Hermitian N)
    (hH : (H : ComplexMatrix N).PosSemidef) (u : MatrixDriver N) :
    ‖matrixScaledTraceNoise H u‖ ≤ scaledMatrixTrace H := by
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (scaledMatrixTrace_nonneg H hH)).mp
  rw [sq_abs]
  exact (single_le_sum (fun a _ => sq_nonneg (matrixScaledTraceNoise H a)) (mem_univ u)).trans
    (matrixScaledTraceNoise_sum_sq_le H hH)

/-- The real-coordinate trace observable used in the matrix Itô formula. -/
noncomputable def matrixScaledTraceTest (N : ℕ) : MatrixCoordinates N →L[ℝ] ℝ :=
  (scaledMatrixTraceCLM N).comp (matrixCoordinates N).symm.toContinuousLinearMap

theorem matrixScaledTraceTest_apply {N : ℕ} (z : MatrixCoordinates N) :
    matrixScaledTraceTest N z = scaledMatrixTrace ((matrixCoordinates N).symm z) :=
  scaledMatrixTraceCLM_apply _

theorem matrixCoordinateTestNoise_scaledTrace {N : ℕ} (z : MatrixCoordinates N)
    (u : MatrixDriverIndex N) :
    matrixCoordinateTestNoise (matrixScaledTraceTest N) z u =
      matrixScaledTraceNoise ((matrixCoordinates N).symm z) (matrixDriver N u) := by
  rw [matrixCoordinateTestNoise, ContinuousLinearMap.fderiv, matrixScaledTraceTest_apply]
  change scaledMatrixTrace ((matrixCoordinates N).symm (matrixCoordinates N
    (matrixNoiseLinear (matrixDirection (matrixDriver N u)) ((matrixCoordinates N).symm z)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, scaledMatrixTrace_noise]

theorem matrixCoordinateTestGenerator_scaledTrace {N : ℕ} (hN : 0 < N) (η : ℝ)
    (z : MatrixCoordinates N) :
    matrixCoordinateTestGenerator η (matrixScaledTraceTest N) z =
      1 / 2 - η * scaledMatrixTrace ((matrixCoordinates N).symm z) / 2 := by
  have hd : fderiv ℝ (matrixScaledTraceTest N) = fun _ => matrixScaledTraceTest N :=
    funext fun _ => (matrixScaledTraceTest N).fderiv
  simp only [matrixCoordinateTestGenerator, hd, fderiv_fun_const,
    Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
  rw [matrixScaledTraceTest_apply]
  change scaledMatrixTrace ((matrixCoordinates N).symm (matrixCoordinates N
    (matrixDrift η ((matrixCoordinates N).symm z)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, scaledMatrixTrace_drift hN]

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}

noncomputable def MatrixSDESolution.scaledTrace (X : MatrixSDESolution D η H₀) : ℝ≥0 → Ω → ℝ :=
  fun t w => scaledMatrixTrace (X.matrix t w)

theorem MatrixSDESolution.scaledTrace_adapted (X : MatrixSDESolution D η H₀) :
    StronglyAdapted D.filtration X.scaledTrace :=
  fun t => continuous_scaledMatrixTrace.comp_stronglyMeasurable (X.matrix_adapted t)

theorem MatrixSDESolution.scaledTrace_continuous (X : MatrixSDESolution D η H₀) :
    ∀ᵐ w ∂P, Continuous (fun t => X.scaledTrace t w) :=
  X.matrix_continuous.mono fun _ hc => continuous_scaledMatrixTrace.comp hc

theorem MatrixSDESolution.scaledTrace_initial (X : MatrixSDESolution D η H₀) :
    X.scaledTrace 0 =ᵐ[P] fun _ => scaledMatrixTrace H₀ :=
  X.matrix_initial.mono fun _ h => congrArg scaledMatrixTrace h

/-- One localized Itô integral of the trace, in the original matrix filtration. -/
noncomputable def MatrixSDESolution.scaledTraceLocalIto (X : MatrixSDESolution D η H₀)
    (u : MatrixDriverIndex N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (fun t w => matrixCoordinateTestNoise (matrixScaledTraceTest N) (X.X t w) u)
    (fun t => (continuous_matrixCoordinateTestNoise _ (matrixScaledTraceTest N).contDiff u).comp_stronglyMeasurable
      (X.adapted t))
    (X.continuous.mono fun _ h => (continuous_matrixCoordinateTestNoise _
      (matrixScaledTraceTest N).contDiff u).comp h)

/-- The finite-dimensional normalized trace equation, at all times on one
event of full measure, including solutions starting from tied spectra. -/
theorem MatrixSDESolution.scaledTrace_equation (X : MatrixSDESolution D η H₀) (hN : 0 < N) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, X.scaledTrace t w = scaledMatrixTrace H₀ +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), (1 / 2 - η * X.scaledTrace r.toNNReal w / 2)) +
      ∑ u : MatrixDriverIndex N, X.scaledTraceLocalIto u t w := by
  filter_upwards [X.ito_C2 (matrixScaledTraceTest N) (matrixScaledTraceTest N).contDiff,
    X.scaledTrace_initial] with w h h₀ t
  have ht := h t
  simp only [matrixScaledTraceTest_apply, matrixCoordinateTestGenerator_scaledTrace hN] at ht
  change X.scaledTrace t w - X.scaledTrace 0 w =
    (∑ u, X.scaledTraceLocalIto u t w) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), 1 / 2 - η * X.scaledTrace r.toNNReal w / 2 at ht
  rw [h₀] at ht
  linarith only [ht]

/-- The quadratic variation of the actual normalized trace along the
uniform Itô meshes, for every fixed horizon. -/
theorem MatrixSDESolution.scaledTrace_quadraticVariation (X : MatrixSDESolution D η H₀)
    (hN : 0 < N) (T : ℝ≥0) :
    TendstoInMeasure P (fun n w => ∑ j ∈ Finset.range (n + 1),
      (X.scaledTrace (uniformItoTime T n (j + 1)) w - X.scaledTrace (uniformItoTime T n j) w) ^ 2)
      atTop (fun w => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        (∑ i, (orderedHermitianEigenvalues (X.matrix r.toNNReal w) i) ^ 2) / (N : ℝ) ^ 2) := by
  let K (u : MatrixDriverIndex N) (t : ℝ≥0) (w : Ω) :=
    matrixCoordinateTestNoise (matrixScaledTraceTest N) (X.X t w) u
  have hK (u : MatrixDriverIndex N) :=
    continuous_matrixCoordinateTestNoise _ (matrixScaledTraceTest N).contDiff u
  have hKa (u : MatrixDriverIndex N) : StronglyAdapted D.filtration (K u) :=
    fun t => (hK u).comp_stronglyMeasurable (X.adapted t)
  have hKc (u : MatrixDriverIndex N) : ∀ᵐ w ∂P, Continuous (fun t => K u t w) :=
    X.continuous.mono fun _ hw => (hK u).comp hw
  let b (t : ℝ≥0) (w : Ω) := 1 / 2 - η * X.scaledTrace t w / 2
  have hb : ∀ᵐ w ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal w) volume s t :=
    X.scaledTrace_continuous.mono fun _ h s t =>
      (continuous_const.sub (((h.comp continuous_real_toNNReal).const_mul η).div_const 2)).intervalIntegrable s t
  have hEq (t : ℝ≥0) :
      (fun w => X.scaledTrace t w - X.scaledTrace 0 w -
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b r.toNNReal w) =ᵐ[P] fun w => ∑ u,
        continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (K u) (hKa u) (hKc u) t w := by
    filter_upwards [X.scaledTrace_equation hN, X.scaledTrace_initial] with w hw h₀
    change X.scaledTrace t w - X.scaledTrace 0 w -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b r.toNNReal w) = ∑ u, X.scaledTraceLocalIto u t w
    rw [h₀]
    linarith only [show X.scaledTrace t w = scaledMatrixTrace H₀ +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b r.toNNReal w) + ∑ u, X.scaledTraceLocalIto u t w from hw t]
  have hSum (t : ℝ≥0) (w : Ω) : (∑ u, K u t w ^ 2) =
      (∑ i, (orderedHermitianEigenvalues (X.matrix t w) i) ^ 2) / (N : ℝ) ^ 2 := by
    simp only [K, matrixCoordinateTestNoise_scaledTrace]
    exact ((matrixDriver N).sum_comp (fun u => (matrixScaledTraceNoise (X.matrix t w) u) ^ 2)).trans
      (matrixScaledTraceNoise_sum_sq (X.matrix t w))
  simpa only [← pow_two, hSum] using
    MatrixBougerol.ContinuousFiniteDriverStateCovariation.continuous_finite_driver_state_covariation_tendstoInMeasure
      D.brownian D.filtration D.adapted D.independent D.cross D.joint K K hKa hKa hKc hKc
      X.scaledTrace X.scaledTrace b b X.scaledTrace_adapted X.scaledTrace_adapted hb hb hEq hEq T

theorem MatrixSDESolution.scaledTrace_quadraticVariation_le (X : MatrixSDESolution D η H₀)
    (hH : (H₀ : ComplexMatrix N).PosSemidef) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (T : ℝ),
        (∑ i, (orderedHermitianEigenvalues (X.matrix r.toNNReal w) i) ^ 2) / (N : ℝ) ^ 2) ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (X.scaledTrace r.toNNReal w) ^ 2 := by
  filter_upwards [X.ae_posSemidef hH, X.matrix_continuous, X.scaledTrace_continuous] with w hPSD hC hΓ T
  have he (i : Fin N) : Continuous (fun r : ℝ => orderedHermitianEigenvalues (X.matrix r.toNNReal w) i) :=
    (continuous_apply i).comp (continuous_orderedHermitianEigenvalues.comp (hC.comp continuous_real_toNNReal))
  have hL := (continuous_finsetSum univ (fun i _ => (he i).pow 2)).div_const ((N : ℝ) ^ 2)
  have hR := (hΓ.comp continuous_real_toNNReal).pow 2
  apply setIntegral_mono_on (hL.intervalIntegrable 0 (T : ℝ)).1
    (hR.intervalIntegrable 0 (T : ℝ)).1 measurableSet_Ioc
  intro r _
  change (∑ i, (orderedHermitianEigenvalues (X.matrix r.toNNReal w) i) ^ 2) / (N : ℝ) ^ 2 ≤
    (X.scaledTrace r.toNNReal w) ^ 2
  rw [← matrixScaledTraceNoise_sum_sq]
  exact matrixScaledTraceNoise_sum_sq_le (X.matrix r.toNNReal w) (hPSD r.toNNReal)

end ISDE.Finite
