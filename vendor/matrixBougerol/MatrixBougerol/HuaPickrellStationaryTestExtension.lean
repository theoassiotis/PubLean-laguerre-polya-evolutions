module

public import MatrixBougerol.HuaPickrellInfinitesimalInvariance

/-! Noncompact test extension for the actual source Hua–Pickrell generator.
The hypotheses are literal flux integrability or sufficient derivative bounds;
no semigroup invariance or backward-equation premise is introduced. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments MatrixBougerol.HuaPickrellMatrix
open MatrixBougerol.HuaPickrellDensityGreen MatrixBougerol.HuaPickrellLogDensityDerivative
open MatrixBougerol.HuaPickrellInfinitesimalInvariance

namespace MatrixBougerol.HuaPickrellStationaryTestExtension

/-- Exact integrability transport through the actual normalized source density. -/
theorem integrable_matrixMeasure_iff (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (g : HermitianMatrix N → ℝ) :
    Integrable g (matrixMeasure s N hs) ↔
      Integrable (fun X => matrixDensity s N hs X*g X) (hermitianEntryMeasure N) := by
  unfold matrixMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_matrixDensity s N hs).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (matrixDensity_pos s N hs _).le, smul_eq_mul]

/-- Noncompact Green identity. Its three integrability assumptions are analytic
conditions on the actual test and its derivative, not a stationarity premise. -/
theorem integrable_test_green_identity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (g : HermitianMatrix N → ℝ) (hg : ContDiff ℝ 1 g) (K : HermitianMatrix N)
    (hg0 : Integrable g (matrixMeasure s N hs))
    (hg1 : Integrable (fun X => fderiv ℝ g X K) (matrixMeasure s N hs))
    (hgs : Integrable (fun X => g X*(Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
      HuaPickrellGeneratorBalance.densityScoreCandidate s X)).re) (matrixMeasure s N hs)) :
    (∫ X, fderiv ℝ g X K ∂matrixMeasure s N hs) =
      -(∫ X, g X*(Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
        HuaPickrellGeneratorBalance.densityScoreCandidate s X)).re ∂matrixMeasure s N hs) := by
  have hi0 := (integrable_matrixMeasure_iff s N hs g).mp hg0
  have hi1 := (integrable_matrixMeasure_iff s N hs _).mp hg1
  have hi2 := (integrable_matrixMeasure_iff s N hs _).mp hgs
  have hiD : Integrable (fun X => fderiv ℝ (matrixDensity s N hs) X K*g X)
      (hermitianEntryMeasure N) := by
    apply hi2.congr
    exact Eventually.of_forall fun X => by
      dsimp only
      rw [fderiv_matrixDensity_apply]
      ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hiD hi1 hi0
    (fun X _ => (hasFDerivAt_matrixDensity s N hs X).differentiableAt)
    (fun X _ => hg.differentiable (by norm_num) X)
  rw [integral_matrixMeasure, integral_matrixMeasure]
  simp only [smul_eq_mul]
  refine h.trans ?_
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by
    dsimp only
    rw [fderiv_matrixDensity_apply]
    ring

/-- Actual generator annihilation on a noncompact C² test class. This extends
the compact theorem using global Haar integration by parts, which already
encodes the vanishing boundary contribution under these integrability inputs. -/
theorem integrable_flux_infinitesimal_stationarity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (h0 : ∀ a : Fin N × Fin N × Bool, Integrable (flux f a) (matrixMeasure s N hs))
    (h1 : ∀ a : Fin N × Fin N × Bool,
      Integrable (fun X => fderiv ℝ (flux f a) X (frame a)) (matrixMeasure s N hs))
    (h2 : ∀ a : Fin N × Fin N × Bool,
      Integrable (fun X => flux f a X*frameScore s X a) (matrixMeasure s N hs)) :
    Integrable (generator s f) (matrixMeasure s N hs) ∧
      (∫ X, generator s f X ∂matrixMeasure s N hs) = 0 := by
  have hi a : Integrable (fun X => fderiv ℝ (flux f a) X (frame a)+
      flux f a X*frameScore s X a) (matrixMeasure s N hs) := (h1 a).add (h2 a)
  have hz a : (∫ X, fderiv ℝ (flux f a) X (frame a)+flux f a X*frameScore s X a
      ∂matrixMeasure s N hs) = 0 := by
    rw [integral_add (h1 a) (h2 a)]
    have h := integrable_test_green_identity s N hs (flux f a)
      (contDiff_flux f hf a) (frame a) (h0 a) (h1 a) (h2 a)
    change (∫ X, fderiv ℝ (flux f a) X (frame a) ∂matrixMeasure s N hs) =
      -(∫ X, flux f a X*frameScore s X a ∂matrixMeasure s N hs) at h
    linarith only [h]
  have he : generator s f = fun X => (1/2:ℝ)*∑ a : Fin N × Fin N × Bool,
      (fderiv ℝ (flux f a) X (frame a)+flux f a X*frameScore s X a) :=
    funext (generator_eq_half_divergence s f hf)
  rw [he]
  refine ⟨(integrable_finsetSum _ fun a _ => hi a).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ fun a _ => hi a]
  simp_rw [hz]
  simp

/-- Uniformly bounded actual flux, directional flux derivative, and
score-weighted flux are a sufficient noncompact test class. -/
theorem bounded_flux_infinitesimal_stationarity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (C0 C1 C2 : (Fin N × Fin N × Bool) → ℝ)
    (h0 : ∀ a X, ‖flux f a X‖ ≤ C0 a)
    (h1 : ∀ a X, ‖fderiv ℝ (flux f a) X (frame a)‖ ≤ C1 a)
    (h2 : ∀ a X, ‖flux f a X*frameScore s X a‖ ≤ C2 a) :
    Integrable (generator s f) (matrixMeasure s N hs) ∧
      (∫ X, generator s f X ∂matrixMeasure s N hs) = 0 := by
  apply integrable_flux_infinitesimal_stationarity s N hs f hf
  · intro a
    exact (integrable_const (C0 a)).mono' (contDiff_flux f hf a).continuous.aestronglyMeasurable
      (Eventually.of_forall (h0 a))
  · intro a
    exact (integrable_const (C1 a)).mono'
      (((contDiff_flux f hf a).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
      (Eventually.of_forall (h1 a))
  · intro a
    exact (integrable_const (C2 a)).mono'
      ((contDiff_flux f hf a).continuous.mul (continuous_score_pairing s N (frame a))).aestronglyMeasurable
      (Eventually.of_forall (h2 a))

end MatrixBougerol.HuaPickrellStationaryTestExtension
