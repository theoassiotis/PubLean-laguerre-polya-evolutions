module

public import LaguerreEvolution.Internal.JacobiSmoothLogGap
public import MatrixBougerol.ScalarFiniteDriverContinuousIto

/-! The upstream literal smooth logarithm has globally bounded first two
actual derivatives at each fixed positive smoothing scale. The bounds are
proved here, without a uniform-in-scale claim. No Jacobi process is used. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace MatrixBougerol.PositiveGeometricEnergy

lemma smoothLogGap_hasDerivAt (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (jacobiSmoothLogGap δ) (deriv (jacobiSmoothLogGap δ) x) x :=
  ((jacobiSmoothLogGap_contDiff δ hδ).differentiable (by norm_num) x).hasDerivAt

lemma smoothLogGap_deriv_hasDerivAt (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (deriv (jacobiSmoothLogGap δ)) (iteratedDeriv 2 (jacobiSmoothLogGap δ) x) x := by
  rw [show (2:ℕ)=1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact ((jacobiSmoothLogGap_contDiff δ hδ).differentiable_deriv_two x).hasDerivAt

/-- Actual global derivative caps, derived from compactness and the literal
logarithmic jets outside the smoothing interval. -/
theorem smoothLogGap_derivative_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ≥0, (∀ x, ‖deriv (jacobiSmoothLogGap δ) x‖ ≤ (D:ℝ)) ∧
      (∀ x, ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) x‖ ≤ (D:ℝ)) := by
  have hd := (jacobiSmoothLogGap_contDiff δ hδ).continuous_deriv (by norm_num)
  have he := (jacobiSmoothLogGap_contDiff δ hδ).continuous_iteratedDeriv 2 (by norm_num)
  let F := fun x => ‖deriv (jacobiSmoothLogGap δ) x‖ + ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) x‖
  have hFc : Continuous F := hd.norm.add he.norm
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (-δ) δ)).exists_bound_of_continuousOn hFc.continuousOn
  let D : ℝ≥0 := (max C (max (1/δ) (1/δ^2))).toNNReal
  have hCD : C ≤ (D:ℝ) := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hδD : 1/δ ≤ (D:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))
  have hδ2D : 1/δ^2 ≤ (D:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))
  have hb x (hx : |x| ≤ δ) : F x ≤ (D:ℝ) :=
    (Real.le_norm_self _).trans ((hC x (abs_le.mp hx)).trans hCD)
  refine ⟨D,?_,?_⟩
  · intro x
    by_cases hx : |x| ≤ δ
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hb x hx)
    · have hx' : δ ≤ |x| := (lt_of_not_ge hx).le
      rw [(jacobiSmoothLogGap_log_jets δ hδ x hx').2.1, norm_div, norm_one, Real.norm_eq_abs]
      exact (one_div_le_one_div_of_le hδ hx').trans hδD
  · intro x
    by_cases hx : |x| ≤ δ
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x hx)
    · have hx' : δ ≤ |x| := (lt_of_not_ge hx).le
      rw [(jacobiSmoothLogGap_log_jets δ hδ x hx').2.2, norm_neg, norm_div, norm_one,
        Real.norm_eq_abs, abs_pow]
      apply (one_div_le_one_div_of_le (sq_pos_of_pos hδ) _).trans hδ2D
      exact (sq_le_sq₀ hδ.le (abs_nonneg x)).mpr hx'

end MatrixBougerol.PositiveGeometricEnergy
