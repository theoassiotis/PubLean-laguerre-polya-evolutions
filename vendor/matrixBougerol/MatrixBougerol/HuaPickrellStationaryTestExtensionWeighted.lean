module

public import MatrixBougerol.HuaPickrellStationaryTestExtensionBounds
public import MatrixBougerol.HuaPickrellScoreBound

/-! Weighted first/second derivative decay supplies the noncompact source
test class without requiring any moment of the Hua–Pickrell state. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments MatrixBougerol.HuaPickrellMatrix
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.HuaPickrellGeneratorBalance

namespace MatrixBougerol.HuaPickrellStationaryTestExtension

noncomputable scoped instance functionalModule (N : ℕ) : Module ℝ (HermitianMatrix N →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toNormedSpace : NormedSpace ℝ (HermitianMatrix N →L[ℝ] ℝ)).toModule

noncomputable scoped instance functionalTopology (N : ℕ) : TopologicalSpace (HermitianMatrix N →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup (HermitianMatrix N →L[ℝ] ℝ)).toUniformSpace.toTopologicalSpace

/-- Literal real trace pairing in its matrix variable. -/
noncomputable def tracePair (N : ℕ) (K : HermitianMatrix N) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  { toFun := fun A => (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*A)).re
    map_add' := fun A B => by simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
    map_smul' := fun r A => by
      simp [Matrix.trace_smul,Complex.real_smul,smul_eq_mul]
    cont := Complex.continuous_re.comp (continuous_const.mul continuous_id).matrix_trace }

set_option backward.isDefEq.respectTransparency false in
lemma norm_frameScore_le (s : ℂ) (N : ℕ) (a : Fin N × Fin N × Bool)
    (X : HermitianMatrix N) (S : ℝ)
    (hS : ‖densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ)‖ ≤ S) :
    ‖frameScore s X a‖ ≤ ‖tracePair N (frame a)‖*S := by
  exact ((tracePair N (frame a)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hS (tracePair N (frame a)).opNorm_nonneg)

set_option backward.isDefEq.respectTransparency false in
/-- Internal estimate version: a uniform bound on the actual score plus
quadratic-weight derivative decay implies actual source generator annihilation.
The score bound is discharged by the independent source resolvent estimate. -/
lemma weighted_derivative_flux_bounds_of_score_bound (s : ℂ) (N : ℕ)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (C1 C2 S : ℝ)
    (hscore : ∀ X : HermitianMatrix N,
      ‖densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ)‖ ≤ S)
    (hDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ f X‖ ≤ C1)
    (hDDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ (fderiv ℝ f) X‖ ≤ C2) :
    ∃ C0 C1 C2 : (Fin N × Fin N × Bool) → ℝ,
      (∀ a X, ‖flux f a X‖ ≤ C0 a) ∧
      (∀ a X, ‖fderiv ℝ (flux f a) X (frame a)‖ ≤ C1 a) ∧
      (∀ a X, ‖flux f a X*frameScore s X a‖ ≤ C2 a) := by
  have hC1 : 0 ≤ C1 :=
    (mul_nonneg (sq_nonneg _) (fderiv ℝ f (0 : HermitianMatrix N)).opNorm_nonneg).trans (hDf 0)
  let A (a : Fin N × Fin N × Bool) : ℝ :=
    2*‖projection N‖*(1+‖(1 : Matrix (Fin N) (Fin N) ℂ)‖)*‖frame a‖
  let D (a : Fin N × Fin N × Bool) : ℝ := 4*‖projection N‖*‖frame a‖*‖frame a‖
  have hA a : 0 ≤ A a := by dsimp only [A]; positivity
  have hD a : 0 ≤ D a := by dsimp only [D]; positivity
  have hflux a X : ‖flux f a X‖ ≤ A a*C1 := by
    calc
      _ ≤ ‖fderiv ℝ f X‖*‖covarianceField (frame a) X‖ := (fderiv ℝ f X).le_opNorm _
      _ ≤ ‖fderiv ℝ f X‖*(A a*(1+‖X‖)^2) :=
        mul_le_mul_of_nonneg_left (norm_covarianceField_le N _ _) (fderiv ℝ f X).opNorm_nonneg
      _ = A a*((1+‖X‖)^2*‖fderiv ℝ f X‖) := by ring
      _ ≤ A a*C1 := mul_le_mul_of_nonneg_left (hDf X) (hA a)
  have hdflux a X : ‖fderiv ℝ (flux f a) X (frame a)‖ ≤ D a*C1+A a*‖frame a‖*C2 := by
    rw [fderiv_flux_apply f hf]
    calc
      _ ≤ ‖fderiv ℝ f X (covarianceFieldDerivative (frame a) X (frame a))‖+
          ‖fderiv ℝ (fderiv ℝ f) X (frame a) (covarianceField (frame a) X)‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ f X‖*‖covarianceFieldDerivative (frame a) X (frame a)‖+
          (‖fderiv ℝ (fderiv ℝ f) X‖*‖frame a‖)*‖covarianceField (frame a) X‖ := by
        apply add_le_add ((fderiv ℝ f X).le_opNorm _)
        exact ((fderiv ℝ (fderiv ℝ f) X (frame a)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) X).le_opNorm _) (norm_nonneg _))
      _ ≤ ‖fderiv ℝ f X‖*(D a*(1+‖X‖)^2)+
          (‖fderiv ℝ (fderiv ℝ f) X‖*‖frame a‖)*(A a*(1+‖X‖)^2) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (norm_covarianceFieldDerivative_apply_le N _ _ _) (fderiv ℝ f X).opNorm_nonneg
        · exact mul_le_mul_of_nonneg_left (norm_covarianceField_le N _ _) (by positivity)
      _ = D a*((1+‖X‖)^2*‖fderiv ℝ f X‖)+
          (A a*‖frame a‖)*((1+‖X‖)^2*‖fderiv ℝ (fderiv ℝ f) X‖) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hDf X) (hD a))
        (mul_le_mul_of_nonneg_left (hDDf X) (mul_nonneg (hA a) (norm_nonneg _)))
  refine ⟨(fun a => A a*C1), (fun a => D a*C1+A a*‖frame a‖*C2),
    (fun a => (A a*C1)*(‖tracePair N (frame a)‖*S)), hflux, hdflux, ?_⟩
  intro a X
  rw [norm_mul]
  exact mul_le_mul (hflux a X) (norm_frameScore_le s N a X S (hscore X))
    (norm_nonneg _) (mul_nonneg (hA a) hC1)


/-- Closed analytic test extension once a bound on the literal source score
is supplied; the following source wrapper discharges that resolvent estimate. -/
theorem weighted_derivative_stationarity_of_score_bound (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (C1 C2 S : ℝ)
    (hscore : ∀ X : HermitianMatrix N,
      ‖densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ)‖ ≤ S)
    (hDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ f X‖ ≤ C1)
    (hDDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ (fderiv ℝ f) X‖ ≤ C2) :
    Integrable (generator s f) (matrixMeasure s N hs) ∧
      (∫ X, generator s f X ∂matrixMeasure s N hs) = 0 := by
  obtain ⟨A,D,E,hA,hD,hE⟩ := weighted_derivative_flux_bounds_of_score_bound s N f hf C1 C2 S hscore hDf hDDf
  exact bounded_flux_infinitesimal_stationarity s N hs f hf A D E hA hD hE

/-- The actual source generator is bounded under the same weighted derivative
estimates. This is pointwise and does not use a Hua–Pickrell moment. -/
theorem weighted_derivative_generator_bounded_of_score_bound (s : ℂ) (N : ℕ)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (C1 C2 S : ℝ)
    (hscore : ∀ X : HermitianMatrix N,
      ‖densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ)‖ ≤ S)
    (hDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ f X‖ ≤ C1)
    (hDDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ (fderiv ℝ f) X‖ ≤ C2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖generator s f X‖ ≤ C := by
  obtain ⟨A,D,E,hA,hD,hE⟩ := weighted_derivative_flux_bounds_of_score_bound s N f hf C1 C2 S hscore hDf hDDf
  let C : ℝ := (1/2:ℝ)*∑ a : Fin N × Fin N × Bool, (D a+E a)
  have hb X : ‖generator s f X‖ ≤ C := by
    rw [generator_eq_half_divergence s f hf X, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_add_le _ _).trans (add_le_add (hD a X) (hE a X)))
  exact ⟨C,(norm_nonneg (generator s f 0)).trans (hb 0),hb⟩


/-- Noncompact source stationary-test theorem with the actual source parameter
range. Quadratic-weight derivative decay discharges all analytic conditions;
no Hua–Pickrell moment or independently supplied score bound is assumed. -/
theorem weighted_derivative_infinitesimal_stationarity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (C1 C2 : ℝ)
    (hDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ f X‖ ≤ C1)
    (hDDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ (fderiv ℝ f) X‖ ≤ C2) :
    Integrable (generator s f) (matrixMeasure s N hs) ∧
      (∫ X, generator s f X ∂matrixMeasure s N hs) = 0 := by
  apply weighted_derivative_stationarity_of_score_bound s N hs f hf C1 C2
    (|-2*(s.re+(N:ℝ))|+|2*s.im|) _ hDf hDDf
  intro X
  simpa only [Fintype.card_fin] using HuaPickrellScoreBound.norm_densityScoreCandidate_le s
    (X : Matrix (Fin N) (Fin N) ℂ) X.isHermitian

/-- The same weighted derivative class has a bounded literal source generator,
for every complex parameter; no probability measure or state moment is needed. -/
theorem weighted_derivative_generator_bounded (s : ℂ) (N : ℕ)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (C1 C2 : ℝ)
    (hDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ f X‖ ≤ C1)
    (hDDf : ∀ X, (1+‖X‖)^2*‖fderiv ℝ (fderiv ℝ f) X‖ ≤ C2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖generator s f X‖ ≤ C := by
  apply weighted_derivative_generator_bounded_of_score_bound s N f hf C1 C2
    (|-2*(s.re+(N:ℝ))|+|2*s.im|) _ hDf hDDf
  intro X
  simpa only [Fintype.card_fin] using HuaPickrellScoreBound.norm_densityScoreCandidate_le s
    (X : Matrix (Fin N) (Fin N) ℂ) X.isHermitian

end MatrixBougerol.HuaPickrellStationaryTestExtension
