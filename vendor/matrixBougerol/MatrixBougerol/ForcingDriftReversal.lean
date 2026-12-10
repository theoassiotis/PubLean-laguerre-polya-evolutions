module

public import MatrixBougerol.HermitianForcingIntegral
public import MatrixBougerol.MatrixInitialCoefficientItoSDE
public import MatrixBougerol.OrdinaryTimeReversal
public import MatrixBougerol.MultiplicativeReverseAdaptation

/-! Ordinary drift conjugation and fixed-horizon reflection for the actual
source forcing. No stochastic-integral assertion or moment bound is used. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientItoSDE MatrixBougerol.MatrixItoProduct
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.OrdinaryTimeReversal

namespace MatrixBougerol.ForcingDriftReversal

variable {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Pure source drift algebra for arbitrary complex matrices. The real
parameter μ retains its sign and the source factor is exactly sqrt(2) μ. -/
lemma forcingDrift_conjugation (μ : ℝ) (C M : Matrix n n ℂ) :
    C*forcingDrift μ M*Cᴴ = forcingDrift μ (C*M) := by
  simp only [forcingDrift, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

omit [Fintype n] in
/-- Literal entrywise matrix Lebesgue-time integrals reverse on a fixed
interval, including the NNReal endpoint convention. -/
lemma matrixTimeIntegral_reverse (a : ℝ≥0 → Ω → Matrix n n ℂ) (T : ℝ≥0) (ω : Ω) :
    matrixTimeIntegral (fun t ω => a (T-t) ω) T ω = matrixTimeIntegral a T ω := by
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · exact integral_reverse_nnreal (fun t => (a t ω i j).re) T
  · exact integral_reverse_nnreal (fun t => (a t ω i j).im) T

/-- Terminal random conjugation followed by ordinary time reversal gives the
same source drift integral. The multiplier need not be measurable, bounded,
or integrable; only continuity of the original M paths is used. -/
theorem forcingDrift_terminal_reversal (μ : ℝ) (C : Ω → Matrix n n ℂ)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P,
      C ω*matrixTimeIntegral (fun t ω => forcingDrift μ (M t ω)) T ω*(C ω)ᴴ =
      matrixTimeIntegral (fun t ω => forcingDrift μ (C ω*M (T-t) ω)) T ω := by
  have hdc := hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc
  filter_upwards [matrixTimeIntegral_initial_two_sided C (fun ω => (C ω)ᴴ)
    (fun t ω => forcingDrift μ (M t ω)) hdc] with ω hp
  calc
    _ = matrixTimeIntegral (fun t ω => C ω*forcingDrift μ (M t ω)*(C ω)ᴴ) T ω := (hp T).symm
    _ = matrixTimeIntegral (fun t ω => C ω*forcingDrift μ (M (T-t) ω)*(C ω)ᴴ) T ω :=
      (matrixTimeIntegral_reverse _ T ω).symm
    _ = _ := by simp only [forcingDrift_conjugation]

/-- The ordinary source drift term for the paper's raw reverse ratio. -/
theorem forcingDrift_reverseMultiplicative (μ : ℝ) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P,
      K T ω*matrixTimeIntegral (fun t ω => forcingDrift μ (M t ω)) T ω*(K T ω)ᴴ =
      matrixTimeIntegral (fun t ω => forcingDrift μ
        (MultiplicativeReverseAdaptation.reverseMultiplicative M K T t ω)) T ω := by
  simpa only [MultiplicativeReverseAdaptation.reverseMultiplicative_eq_unclipped] using
    forcingDrift_terminal_reversal μ (K T) M hMc T

end MatrixBougerol.ForcingDriftReversal
