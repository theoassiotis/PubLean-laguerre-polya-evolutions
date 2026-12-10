module

public import HuaPickrell.BoundaryMatrixCorners
public import HuaPickrell.BoundaryEscape
public import OrbitalBeta.Boundary.JointDiagonalCharacteristic

/-! # Fourier realisation of the pure Hua–Pickrell boundary links

For arXiv:1703.01813v3, Theorem 2.1 and Corollary 5.3, the finite law is the
Haar mixture of the pure beta-two row marginal. The checked principal-corner
laws identify its joint matrix diagonal. Applying unitary invariance at a
Hermitian Fourier argument reduces the transform to that joint diagonal.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace HuaPickrell.BoundaryMatrix

universe u

open OrbitalBeta.Draft
open OrbitalBeta.Foundations
open HuaPickrell.OrbitalBoundary

/-- The finite Hermitian law obtained by Haar mixing at the pure spectral row. -/
def boundaryMatrixProbability (k : ℕ) (w : Boundary) :
    ProbabilityMeasure (Hermitian (k + 1)) :=
  ⟨orbitalKernel (k + 1) ∘ₘ
    (lawRowMarginals (betaBoundary.pure (boundaryHomeomorph.symm w)) k :
      Measure (Row (k + 1))), inferInstance⟩

theorem orderedSpectrum_eq_spectrum {n : ℕ} :
    (@orderedSpectrum n) = rowHomeomorph n ∘ spectrum := rfl

theorem boundaryMatrixProbability_spectrum (k : ℕ) (w : Boundary) :
    (boundaryMatrixProbability k w : Measure (Hermitian (k + 1))).map orderedSpectrum =
      orbitalLink k w := by
  have hr : Measurable (rowHomeomorph (k + 1)) :=
    (rowHomeomorph (k + 1)).toMeasurableEquiv.measurable
  rw [orderedSpectrum_eq_spectrum, ← Measure.map_map hr (measurable_spectrum _)]
  change
    ((orbitalKernel (k + 1) ∘ₘ
      (lawRowMarginals (betaBoundary.pure (boundaryHomeomorph.symm w)) k :
        Measure (Row (k + 1)))).map spectrum).map (rowHomeomorph (k + 1)) = _
  rw [spectral_mixture_spectrum]
  unfold orbitalLink rowForward parameterBack pushKernel
  rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (rowHomeomorph (k + 1)).toMeasurableEquiv.measurable, Kernel.comap_apply, nativeLink_apply]
  rfl

private theorem trace_conj_diagonalize {n : ℕ} (T A : Hermitian n) :
    (Matrix.trace (T.val * (conjugate T.property.eigenvectorUnitary A).val)).re =
      ∑ i, T.property.eigenvalues i * realDiagonal A i := by
  let U : UnitaryMatrix n := T.property.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℂ := U.val
  let eigen := T.property.eigenvalues
  let D := (diagonal eigen).val
  have hV : star V * V = 1 := Unitary.coe_star_mul_self U
  have hspec : T.val = V * D * star V := T.property.spectral_theorem
  have htrace : Matrix.trace (T.val * (conjugate U A).val) = Matrix.trace (D * A.val) := by
    calc
      _ = Matrix.trace ((V * D * star V) * (V * A.val * star V)) :=
        congrArg (fun M => Matrix.trace (M * (conjugate U A).val)) hspec
      _ = Matrix.trace (V * D * (star V * V) * A.val * star V) := by
        simp only [mul_assoc]
      _ = Matrix.trace (V * (D * A.val) * star V) := by
        rw [hV, Matrix.mul_one, mul_assoc V D _]
      _ = Matrix.trace (D * A.val) := by
        rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  change (Matrix.trace (T.val * (conjugate U A).val)).re = ∑ i, eigen i * realDiagonal A i
  rw [htrace]
  simp only [D, Matrix.trace, Matrix.diag_apply, Complex.re_sum, diagonal, Matrix.diagonal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, realDiagonal]

private theorem integral_trace_char_eq_jointDiagonal {n : ℕ}
    (μ : Measure (Hermitian n)) (hμ : UnitarilyInvariant μ) (T : Hermitian n) :
    (∫ H : Hermitian n, Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ)) ∂μ) =
      OrbitalBeta.jointDiagonalFourier (μ.map realDiagonal) T.property.eigenvalues := by
  let U : UnitaryMatrix n := T.property.eigenvectorUnitary
  let eigen := T.property.eigenvalues
  let f : Hermitian n → ℂ := fun A =>
    Complex.exp (Complex.I * ((Matrix.trace (T.val * A.val)).re : ℂ))
  have hf : Continuous f := by
    unfold f
    have hval : Continuous (Subtype.val : Hermitian n → Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val
    fun_prop
  let g : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp ((∑ i, (eigen i : ℂ) * (x i : ℂ)) * Complex.I)
  have hg : Continuous g := by
    unfold g
    fun_prop
  change (∫ H, f H ∂μ) = OrbitalBeta.jointDiagonalFourier (μ.map realDiagonal) eigen
  rw [OrbitalBeta.jointDiagonalFourier_eq_integral]
  calc
    _ = ∫ A, f A ∂(μ.map (conjugate U)) := by rw [hμ U]
    _ = ∫ A, f (conjugate U A) ∂μ :=
      integral_map (measurable_conjugate U).aemeasurable hf.aestronglyMeasurable
    _ = ∫ A, g (realDiagonal A) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with A
      change Complex.exp (Complex.I * ((Matrix.trace (T.val * (conjugate U A).val)).re : ℂ)) =
        Complex.exp ((∑ i, (eigen i : ℂ) * (realDiagonal A i : ℂ)) * Complex.I)
      rw [trace_conj_diagonalize]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm Complex.I, eigen]
    _ = _ := (integral_map (measurable_realDiagonal n).aemeasurable hg.aestronglyMeasurable).symm

/-- The realised finite law has the precise Hua–Pickrell boundary Fourier
transform at every Hermitian argument. -/
theorem boundaryMatrixProbability_fourier (k : ℕ) (w : Boundary) :
    IsBoundaryMatrixLaw w (boundaryMatrixProbability k w) := by
  let ω := boundaryHomeomorph.symm w
  let μ := (boundaryMatrixProbability k w : Measure (Hermitian (k + 1)))
  have hμ : UnitarilyInvariant μ := spectral_mixture_invariant _
  have hdiag : μ.map realDiagonal = Measure.pi
      (fun _ : Fin (k + 1) => finiteDiagonalLaw thetaOne ω) := by
    have hc : μ.map realDiagonal =
        (prefixJointDiagonalLaw (betaBoundary.pure ω) k : Measure (Fin (k + 1) → ℝ)) :=
      coherent_spectralMixture_diagonal thetaOne rfl (betaBoundary.pure ω)
        (nativePure_coherent ω) k
    rw [hc, pure_prefix_diagonal]
    rfl
  intro T
  change (∫ H : Hermitian (k + 1),
      Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ)) ∂μ) = _
  rw [integral_trace_char_eq_jointDiagonal μ hμ T, hdiag,
    OrbitalBeta.jointDiagonalFourier_finiteDiagonalLaw_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← characteristic_thetaOne, Homeomorph.apply_symm_apply]

/-- The concrete Fourier-to-spectrum identification used in Corollary 5.3. -/
theorem boundaryFourierIdentification : BoundaryFourierIdentification :=
  boundaryFourierIdentification_of_realisation fun k w =>
    ⟨boundaryMatrixProbability k w, boundaryMatrixProbability_fourier k w,
      boundaryMatrixProbability_spectrum k w⟩

/-- The existing pure-array kernel is the boundary link specified by the
finite Hermitian Fourier law, at every level. -/
theorem orbitalLink_isBoundaryLink (k : ℕ) : IsBoundaryLink (orbitalLink k) := by
  refine ⟨inferInstance, fun w => ⟨boundaryMatrixProbability k w,
    boundaryMatrixProbability_fourier k w, (boundaryMatrixProbability_spectrum k w).symm⟩⟩

/-- The complete Feller boundary classification input for the Hua–Pickrell lift. -/
theorem boundaryClassificationInput : BoundaryClassificationInput :=
  boundaryClassificationInput_of_orbital_and_fourier boundaryFourierIdentification

/-- Corollary 5.3 with its three named finite-level inputs. -/
theorem corollary53_of_finite (h43 : Lemma43.{u}) (h44 : Proposition44.{u})
    (h51 : Theorem51.{u}) : Corollary53.{u} :=
  BoundaryHP.corollary53_of_finite_and_classification boundaryClassificationInput h43 h44 h51

end HuaPickrell.BoundaryMatrix
