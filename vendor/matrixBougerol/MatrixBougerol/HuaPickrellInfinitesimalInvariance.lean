module

public import MatrixBougerol.HuaPickrellInfinitesimalInvarianceFrame
public import MatrixBougerol.HuaPickrellDensityGreen

/-! Compact C² test infinitesimal stationarity for the actual finite
Hua–Pickrell density. This is not a semigroup-invariance theorem. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments MatrixBougerol.HuaPickrellMatrix MatrixBougerol.HuaPickrellDensityGreen

namespace MatrixBougerol.HuaPickrellInfinitesimalInvariance

noncomputable def flux {N : ℕ} (f : HermitianMatrix N → ℝ) (a : Fin N × Fin N × Bool)
    (X : HermitianMatrix N) : ℝ := fderiv ℝ f X (covarianceField (frame a) X)

lemma contDiff_flux {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (a : Fin N × Fin N × Bool) : ContDiff ℝ 1 (flux f a) :=
  (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply (contDiff_covarianceField _)

lemma hasCompactSupport_flux {N : ℕ} (f : HermitianMatrix N → ℝ)
    (hc : HasCompactSupport f) (a : Fin N × Fin N × Bool) : HasCompactSupport (flux f a) := by
  apply (hc.fderiv ℝ).mono'
  intro X hX
  apply (subset_tsupport (f := fderiv ℝ f))
  intro hzero
  exact hX (by simp only [flux,hzero,_root_.zero_apply])

/-- Actual differentiation of the flux, including the derivative of the
state-dependent covariance field. -/
lemma fderiv_flux_apply {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (a : Fin N × Fin N × Bool) (X K : HermitianMatrix N) :
    fderiv ℝ (flux f a) X K =
      fderiv ℝ f X (covarianceFieldDerivative (frame a) X K) +
      fderiv ℝ (fderiv ℝ f) X K (covarianceField (frame a) X) := by
  have h := ((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable (by norm_num) X).hasFDerivAt.clm_apply
    (hasFDerivAt_covarianceField (frame a) X)
  exact congrArg (fun L => L K) h.fderiv

/-- The intrinsic source generator, with the full covariance contraction. -/
noncomputable def generator {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (X : HermitianMatrix N) : ℝ :=
  fderiv ℝ f X (driftState s X) + (1/2 : ℝ)*
    ∑ a : Fin N × Fin N × Bool,
      fderiv ℝ (fderiv ℝ f) X (frame a) (covarianceField (frame a) X)

/-- The source drift/score/divergence identity supplies the literal
pointwise divergence form; no generator identity is presumed. -/
theorem generator_eq_half_divergence {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (hf : ContDiff ℝ 2 f) (X : HermitianMatrix N) :
    generator s f X = (1/2 : ℝ)*∑ a : Fin N × Fin N × Bool,
      (fderiv ℝ (flux f a) X (frame a)+flux f a X*frameScore s X a) := by
  have h := congrArg (fderiv ℝ f X) (intrinsic_generator_balance s X)
  simp only [map_add,map_smul,map_sum,smul_eq_mul] at h
  simp_rw [fderiv_flux_apply f hf]
  simp only [Finset.sum_add_distrib,generator,flux]
  have he : (∑ a : Fin N × Fin N × Bool,
      frameScore s X a * fderiv ℝ f X (covarianceField (frame a) X)) =
      ∑ a : Fin N × Fin N × Bool,
        fderiv ℝ f X (covarianceField (frame a) X)*frameScore s X a := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he] at h
  linarith only [h]

/-- The actual independently normalized Hua–Pickrell probability annihilates
the intrinsic source generator on compact C² scalar tests. Integrability is
proved together with the identity; semigroup invariance is not concluded. -/
theorem compact_test_infinitesimal_stationarity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (generator s f) (matrixMeasure s N hs) ∧
      (∫ X, generator s f X ∂matrixMeasure s N hs) = 0 := by
  have hd a : Integrable (fun X => fderiv ℝ (flux f a) X (frame a)) (matrixMeasure s N hs) :=
    (((contDiff_flux f hf a).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hasCompactSupport_flux f hc a).fderiv_apply ℝ (frame a))
  have hg a : Integrable (fun X => flux f a X*frameScore s X a) (matrixMeasure s N hs) :=
    ((contDiff_flux f hf a).continuous.mul (continuous_score_pairing s N (frame a))).integrable_of_hasCompactSupport
      ((hasCompactSupport_flux f hc a).mul_right)
  have hi a : Integrable (fun X => fderiv ℝ (flux f a) X (frame a)+flux f a X*frameScore s X a)
      (matrixMeasure s N hs) := (hd a).add (hg a)
  have hz a : (∫ X, fderiv ℝ (flux f a) X (frame a)+flux f a X*frameScore s X a
      ∂matrixMeasure s N hs) = 0 := by
    rw [integral_add (hd a) (hg a)]
    have h := matrixMeasure_green_identity s N hs (flux f a)
      (contDiff_flux f hf a) (hasCompactSupport_flux f hc a) (frame a)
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

end MatrixBougerol.HuaPickrellInfinitesimalInvariance
