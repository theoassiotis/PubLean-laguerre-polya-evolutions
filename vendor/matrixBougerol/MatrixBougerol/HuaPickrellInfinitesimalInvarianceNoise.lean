module

public import MatrixBougerol.HuaPickrellInfinitesimalInvariance

/-! The compact-test identity uses the actual equation-(6) noise Hessian,
identified by the proved source covariance and intrinsic Parseval frame. -/

@[expose] public section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments MatrixBougerol.HuaPickrellGeneratorBalance MatrixBougerol.HuaPickrellMatrix

namespace MatrixBougerol.HuaPickrellInfinitesimalInvariance

noncomputable def pairing {N : ℕ} (H K : HermitianMatrix N) : ℝ :=
  (Matrix.trace ((H : Matrix (Fin N) (Fin N) ℂ)*(K : Matrix (Fin N) (Fin N) ℂ))).re

lemma pairing_comm {N : ℕ} (H K : HermitianMatrix N) : pairing H K = pairing K H :=
  congrArg Complex.re (Matrix.trace_mul_comm _ _)

noncomputable def noiseState {N : ℕ} (X : HermitianMatrix N) (a : Fin N × Fin N × Bool) :
    HermitianMatrix N :=
  ⟨SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X,
    (SDECoefficients.diffusionDirection_isHermitian _ _).isSelfAdjoint⟩

lemma driftState_coe {N : ℕ} (s : ℂ) (X : HermitianMatrix N) :
    (driftState s X : Matrix (Fin N) (Fin N) ℂ) = SDECoefficients.drift s X :=
  Equation6CoordinateLipschitz.hermitianProjection_eq _
    (SDECoefficients.drift_isHermitian s _ X.isHermitian)

lemma noiseState_coe_eq_paper {N : ℕ} (X : HermitianMatrix N) (a : Fin N × Fin N × Bool) :
    (noiseState X a : Matrix (Fin N) (Fin N) ℂ) =
      NoiseAlgebra.direction a * CFC.sqrt ((1/2:ℝ) • (1+(X : Matrix (Fin N) (Fin N) ℂ)^2)) +
        CFC.sqrt ((1/2:ℝ) • (1+(X : Matrix (Fin N) (Fin N) ℂ)^2)) * (NoiseAlgebra.direction a)ᴴ :=
  SDECoefficients.diffusionDirection_eq_paper _ _ X.isHermitian

/-- The proved matrix Parseval identity transported to the genuine Hermitian carrier. -/
lemma intrinsic_frame_parseval {N : ℕ} (K : HermitianMatrix N) :
    (∑ a : Fin N × Fin N × Bool, pairing (frame a) K • frame a) = K := by
  have h := congrArg (projection N) (hermitianFrame_parseval (K : Matrix (Fin N) (Fin N) ℂ) K.isHermitian)
  have hp a : projection N (hermitianFrame a) = frame a := projection_coe (frame a)
  simp only [map_sum,map_smul,hp,projection_coe] at h
  exact h

/-- The actual source noise covariance as an equality of Hermitian matrices. -/
lemma intrinsic_source_noise_covariance {N : ℕ} (X K : HermitianMatrix N) :
    (∑ a : Fin N × Fin N × Bool, pairing (noiseState X a) K • noiseState X a) =
      covarianceField K X := by
  have h := congrArg (projection N) (source_noise_HS_covariance
    (X : Matrix (Fin N) (Fin N) ℂ) K X.isHermitian K.isHermitian)
  have hp a : projection N (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X) =
      noiseState X a := projection_coe (noiseState X a)
  simp only [map_sum,map_smul,hp] at h
  exact h

/-- Every real continuous bilinear form has the same full noise contraction
as the intrinsic covariance/Parseval expression. No Hessian symmetry is needed. -/
theorem source_noise_bilinear_contraction {N : ℕ} (X : HermitianMatrix N)
    (B : HermitianMatrix N →L[ℝ] HermitianMatrix N →L[ℝ] ℝ) :
    (∑ a : Fin N × Fin N × Bool, B (noiseState X a) (noiseState X a)) =
      ∑ p : Fin N × Fin N × Bool, B (frame p) (covarianceField (frame p) X) := by
  calc
    _ = ∑ a : Fin N × Fin N × Bool, ∑ p : Fin N × Fin N × Bool,
        pairing (frame p) (noiseState X a)*B (frame p) (noiseState X a) := by
      apply Finset.sum_congr rfl
      intro a _
      have h := congrArg (fun K => B K (noiseState X a)) (intrinsic_frame_parseval (noiseState X a))
      simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using h.symm
    _ = ∑ p : Fin N × Fin N × Bool, ∑ a : Fin N × Fin N × Bool,
        pairing (frame p) (noiseState X a)*B (frame p) (noiseState X a) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← intrinsic_source_noise_covariance X (frame p),map_sum]
      simp only [map_smul,smul_eq_mul,pairing_comm]

/-- The generator expressed using the literal source diffusion directions. -/
noncomputable def noiseGenerator {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (X : HermitianMatrix N) : ℝ :=
  fderiv ℝ f X (driftState s X) + (1/2 : ℝ)*
    ∑ a : Fin N × Fin N × Bool,
      fderiv ℝ (fderiv ℝ f) X (noiseState X a) (noiseState X a)

lemma noiseGenerator_eq_generator {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (X : HermitianMatrix N) : noiseGenerator s f X = generator s f X := by
  unfold noiseGenerator generator
  rw [source_noise_bilinear_contraction]

/-- Actual compact C² test infinitesimal stationarity for equation (6), with
its literal source diffusion Hessian. The genuine HP integral is finite. -/
theorem compact_test_source_noise_stationarity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (noiseGenerator s f) (matrixMeasure s N hs) ∧
      (∫ X, noiseGenerator s f X ∂matrixMeasure s N hs) = 0 := by
  have h : noiseGenerator s f = generator s f := funext (noiseGenerator_eq_generator s f)
  rw [h]
  exact compact_test_infinitesimal_stationarity s N hs f hf hc

end MatrixBougerol.HuaPickrellInfinitesimalInvariance
