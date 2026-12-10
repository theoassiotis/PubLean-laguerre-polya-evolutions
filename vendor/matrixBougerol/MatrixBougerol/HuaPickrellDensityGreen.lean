module

public import MatrixBougerol.HuaPickrellLogDensityDerivative
public import CauchyMoments.HermitianMeasureInvariance
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual normalized Hua–Pickrell integration by parts on the genuine
Hermitian carrier and the paper's entry-Lebesgue measure. Compact C1 test
functions supply all required product integrability. No invariant diffusion
law or semigroup stationarity is asserted. -/

@[expose] public section

open Set Filter MeasureTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments
open MatrixBougerol.HuaPickrellMatrix MatrixBougerol.HuaPickrellLogDensityDerivative

namespace MatrixBougerol.HuaPickrellDensityGreen

lemma continuous_densityScoreCandidate (s : ℂ) (N : ℕ) :
    Continuous (fun H : HermitianMatrix N => HuaPickrellGeneratorBalance.densityScoreCandidate s
      (H : Matrix (Fin N) (Fin N) ℂ)) := by
  have hg : Continuous (fun H : HermitianMatrix N => (1 : Matrix (Fin N) (Fin N) ℂ)+
      (H : Matrix (Fin N) (Fin N) ℂ)^2) := continuous_const.add (continuous_subtype_val.pow 2)
  have hq : Continuous (fun H : HermitianMatrix N =>
      ((1 : Matrix (Fin N) (Fin N) ℂ)+(H : Matrix (Fin N) (Fin N) ℂ)^2)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro H
    have hdet : ((1 : Matrix (Fin N) (Fin N) ℂ)+(H : Matrix (Fin N) (Fin N) ℂ)^2).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (HuaPickrellGeneratorBalance.one_add_sq_isUnit _ H.isHermitian)).ne_zero
    have hi : ContinuousAt Ring.inverse
        ((1 : Matrix (Fin N) (Fin N) ℂ)+(H : Matrix (Fin N) (Fin N) ℂ)^2).det := by
      have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := by
        funext z
        exact Ring.inverse_eq_inv z
      rw [he]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv _ hi).comp
      (f := fun K : HermitianMatrix N => (1 : Matrix (Fin N) (Fin N) ℂ)+
        (K : Matrix (Fin N) (Fin N) ℂ)^2) (x := H) hg.continuousAt
  convert ((continuous_subtype_val.mul hq).const_smul (-2*(s.re+(N:ℝ)))).add
    (hq.const_smul (2*s.im)) using 1
  funext H
  simp only [HuaPickrellGeneratorBalance.densityScoreCandidate, Fintype.card_fin,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply]

lemma continuous_score_pairing (s : ℂ) (N : ℕ) (K : HermitianMatrix N) :
    Continuous (fun H : HermitianMatrix N => (Matrix.trace
      ((K : Matrix (Fin N) (Fin N) ℂ)*HuaPickrellGeneratorBalance.densityScoreCandidate s
        (H : Matrix (Fin N) (Fin N) ℂ))).re) :=
  Complex.continuous_re.comp (continuous_const.mul (continuous_densityScoreCandidate s N)).matrix_trace

lemma continuous_fderiv_matrixDensity_apply (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (K : HermitianMatrix N) : Continuous (fun H => fderiv ℝ (matrixDensity s N hs) H K) := by
  have he : (fun H => fderiv ℝ (matrixDensity s N hs) H K) =
      fun H : HermitianMatrix N => matrixDensity s N hs H * (Matrix.trace
        ((K : Matrix (Fin N) (Fin N) ℂ)*HuaPickrellGeneratorBalance.densityScoreCandidate s
          (H : Matrix (Fin N) (Fin N) ℂ))).re :=
    funext fun H => fderiv_matrixDensity_apply s N hs H K
  rw [he]
  exact (continuous_matrixDensity s N hs).mul (continuous_score_pairing s N K)

/-- Actual normalized Hua–Pickrell Green identity in every fixed Hermitian
direction. All product integrability and source density derivatives are
proved; no integration-by-parts or score hypothesis is supplied. -/
theorem density_green_identity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (K : HermitianMatrix N) :
    (∫ H, (fderiv ℝ f H K)*matrixDensity s N hs H ∂hermitianEntryMeasure N) =
      -(∫ H, f H*matrixDensity s N hs H*(Matrix.trace
        ((K : Matrix (Fin N) (Fin N) ℂ)*HuaPickrellGeneratorBalance.densityScoreCandidate s
          (H : Matrix (Fin N) (Fin N) ℂ))).re ∂hermitianEntryMeasure N) := by
  let ρ := matrixDensity s N hs
  have hρc : Continuous ρ := continuous_matrixDensity s N hs
  have hdc : Continuous (fun H => fderiv ℝ f H K) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDρc := continuous_fderiv_matrixDensity_apply s N hs K
  have hi1 : Integrable (fun H => fderiv ℝ ρ H K*f H) (hermitianEntryMeasure N) :=
    (hDρc.mul hf.continuous).integrable_of_hasCompactSupport (hc.mul_left)
  have hi2 : Integrable (fun H => ρ H*fderiv ℝ f H K) (hermitianEntryMeasure N) :=
    (hρc.mul hdc).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ K).mul_left)
  have hi3 : Integrable (fun H => ρ H*f H) (hermitianEntryMeasure N) :=
    (hρc.mul hf.continuous).integrable_of_hasCompactSupport (hc.mul_left)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := hermitianEntryMeasure N) (f := ρ) (g := f) (v := K) hi1 hi2 hi3
    (fun H _ => (hasFDerivAt_matrixDensity s N hs H).differentiableAt)
    (fun H _ => hf.differentiable (by norm_num) H)
  calc
    _ = ∫ H, ρ H*fderiv ℝ f H K ∂hermitianEntryMeasure N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun H => mul_comm _ _
    _ = -(∫ H, fderiv ℝ ρ H K*f H ∂hermitianEntryMeasure N) := hIBP
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun H => by
        dsimp only [ρ]
        rw [fderiv_matrixDensity_apply s N hs H K]
        ring

/-- The actual independently defined Hua–Pickrell law integrates against
its actual positive entry-Lebesgue density. No integrability premise is needed
for this general Bochner integral transport identity. -/
theorem integral_matrixMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re) (f : HermitianMatrix N → E) :
    (∫ H, f H ∂matrixMeasure s N hs) =
      ∫ H, matrixDensity s N hs H • f H ∂hermitianEntryMeasure N := by
  unfold matrixMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((continuous_matrixDensity s N hs).measurable.ennreal_ofReal)
    (Eventually.of_forall fun H => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (matrixDensity_pos s N hs _).le]

/-- The same actual Green identity as an expectation under the independently
defined normalized Hua–Pickrell matrix measure. This is not a claim of
invariance for a stochastic evolution. -/
theorem matrixMeasure_green_identity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (K : HermitianMatrix N) :
    (∫ H, fderiv ℝ f H K ∂matrixMeasure s N hs) =
      -(∫ H, f H*(Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
        HuaPickrellGeneratorBalance.densityScoreCandidate s (H : Matrix (Fin N) (Fin N) ℂ))).re
          ∂matrixMeasure s N hs) := by
  rw [integral_matrixMeasure,integral_matrixMeasure]
  simp only [smul_eq_mul]
  calc
    _ = ∫ H, (fderiv ℝ f H K)*matrixDensity s N hs H ∂hermitianEntryMeasure N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun H => mul_comm _ _
    _ = _ := (density_green_identity s N hs f hf hc K).trans (by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun H => by ring)

end MatrixBougerol.HuaPickrellDensityGreen
