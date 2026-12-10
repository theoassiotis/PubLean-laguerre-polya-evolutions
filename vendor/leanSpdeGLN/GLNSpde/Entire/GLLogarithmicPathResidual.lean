import GLNSpde.Boundary.PositiveGLISDEPathLimit
import GLNSpde.Entire.GLLogarithmicCovariation
import GLNSpde.Entire.GLLogarithmicDriftContinuity
import GLNSpde.Stochastic.LocalMartingaleWeakLimit

/-! The logarithmic residual and its compensated bracket in Proposition
2.19 of arXiv:2605.06429v1. The limit uses the same compact-open path
convergence and canonical local martingale stability as Proposition 2.18. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde

open Draft

/-- The mixed derivative of the normalized bilinear bracket kernel, with
one formula for equal and unequal nonreal spectral points. -/
def glLogCovariationDensity (f : Entire) (z w : ℂ) : ℂ :=
  deriv (fun a => deriv (logarithmicCovariationKernel f a) w) z

/-- The time-integrated logarithmic equation residual at a fixed spectral point. -/
def glLogResidual (θ : ℝ) (z : ℂ) (t : Time) (p : Path LPPlus) : ℂ :=
  entireLogDerivative (p t).val z - entireLogDerivative (p 0).val z -
    timeIntegral (fun r => deriv (glLogarithmicDrift θ (p r).val) z) t

/-- The complex bilinear product compensated by the bracket in (54). -/
def glLogCompensatedBracket (θ : ℝ) (z w : ℂ) (t : Time) (p : Path LPPlus) : ℂ :=
  glLogResidual θ z t p * glLogResidual θ w t p -
    timeIntegral (fun r => glLogCovariationDensity (p r).val z w) t

theorem glLogResidual_equation (θ : ℝ) (z : ℂ) (t : Time) (p : Path LPPlus) :
    entireLogDerivative (p t).val z = entireLogDerivative (p 0).val z + glLogResidual θ z t p +
      timeIntegral (fun r => deriv (glLogarithmicDrift θ (p r).val) z) t := by
  unfold glLogResidual
  ring

@[simp] theorem glLogResidual_zero (θ : ℝ) (z : ℂ) (p : Path LPPlus) :
    glLogResidual θ z 0 p = 0 := by
  simp [glLogResidual, timeIntegral]

@[simp] theorem glLogCompensatedBracket_zero (θ : ℝ) (z w : ℂ) (p : Path LPPlus) :
    glLogCompensatedBracket θ z w 0 p = 0 := by
  simp [glLogCompensatedBracket, timeIntegral]

theorem continuous_glLogResidual_joint (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun q : Path LPPlus × Time => glLogResidual θ z q.2 q.1) := by
  have hψ := continuous_positiveLogDerivative z hz
  exact ((hψ.comp continuous_eval).sub
    (hψ.comp ((continuous_eval_const (0 : Time)).comp continuous_fst))).sub
      (continuous_path_timeIntegral (continuous_glLogarithmicDriftDerivative θ z hz))

theorem measurable_glLogResidual (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0) (t : Time) :
    Measurable[pathFiltration t] (glLogResidual θ z t) := by
  have he (s : Time) (hs : s ≤ t) :
      Measurable[pathFiltration t] (fun p : Path LPPlus => entireLogDerivative (p s).val z) :=
    (continuous_positiveLogDerivative z hz).measurable.comp (pathFiltration_measurable_eval s t hs)
  exact ((he t le_rfl).sub (he 0 bot_le)).sub
    (pathFiltration_measurable_timeIntegral (continuous_glLogarithmicDriftDerivative θ z hz) t)

theorem continuous_glLogCompensatedBracket_joint (θ : ℝ) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Continuous (fun q : Path LPPlus × Time => glLogCompensatedBracket θ z w q.2 q.1) :=
  ((continuous_glLogResidual_joint θ z hz).mul (continuous_glLogResidual_joint θ w hw)).sub
    (continuous_path_timeIntegral (continuous_glLogarithmicBracketDensity z w hz hw))

theorem measurable_glLogCompensatedBracket (θ : ℝ) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (t : Time) :
    Measurable[pathFiltration t] (glLogCompensatedBracket θ z w t) :=
  ((measurable_glLogResidual θ z hz t).mul (measurable_glLogResidual θ w hw t)).sub
    (pathFiltration_measurable_timeIntegral (continuous_glLogarithmicBracketDensity z w hz hw) t)

private theorem glLog_complexLocalMartingale_of_weakLimit {μ : PathLaw LPPlus} {μN : ℕ → PathLaw LPPlus}
    (hμ : Tendsto μN atTop (𝓝 μ)) (X : Process (Path LPPlus) ℂ)
    (hX : Continuous (fun q : Path LPPlus × Time => X q.2 q.1))
    (hXa : ∀ t, Measurable[pathFiltration t] (X t)) (hX0 : ∀ p, X 0 p = 0)
    (hN : ∀ n, isComplexLocalMartingale (μN n : Measure (Path LPPlus)) pathFiltration X) :
    isComplexLocalMartingale (μ : Measure (Path LPPlus)) pathFiltration X := by
  have transfer (f : ℂ →L[ℝ] ℝ)
      (hf : ∀ n, isLocalMartingale (μN n : Measure (Path LPPlus)) pathFiltration (fun t p => f (X t p))) :
      isLocalMartingale (μ : Measure (Path LPPlus)) pathFiltration (fun t p => f (X t p)) := by
    let Y (p : Path LPPlus) : Path ℝ :=
      ⟨fun t => f (X t p), (f.continuous.comp hX).comp (continuous_const.prodMk continuous_id)⟩
    have hY : Continuous Y := ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp hX)
    exact isLocalMartingale_of_weakLimit hμ Y hY (fun t => f.continuous.measurable.comp (hXa t))
      (fun p => by change f (X 0 p) = 0; rw [hX0, map_zero]) hf
  exact ⟨transfer Complex.reCLM (fun n => (hN n).1), transfer Complex.imCLM (fun n => (hN n).2)⟩

/-- The verified finite logarithmic martingale identities pass to the
actual GL entire path law at every enhanced start. Strict approximating
rows suffice for this passage, including when the limit start has ties or
zero particles. -/
theorem glLogarithmicSPDE_of_finiteTests (θ : ℝ)
    (hFinite : ∀ (n : ℕ) (x : StrictWPlus (n+1)),
      let μ := (finiteGLPolynomialLaw (closedGLFiniteLaw θ x.val) : Measure (Path LPPlus))
      (∀ z : ℂ, z.im ≠ 0 → isComplexLocalMartingale μ pathFiltration (glLogResidual θ z)) ∧
      ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
        isComplexLocalMartingale μ pathFiltration (glLogCompensatedBracket θ z w))
    (v : UpsilonPlus) :
    let μ := (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))
    (∀ z : ℂ, z.im ≠ 0 → isComplexLocalMartingale μ pathFiltration (glLogResidual θ z)) ∧
    ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
      isComplexLocalMartingale μ pathFiltration (glLogCompensatedBracket θ z w) := by
  obtain ⟨a, ha⟩ := exists_strictGLApproximation v
  have hμ := finiteGLPolynomialLaw_tendsto_of_glEnhancedPathLimit (glBoundaryPathFamily_spec θ).2
    v (fun n => (a n).val) ha
  refine ⟨fun z hz => ?_, fun z w hz hw => ?_⟩
  · exact glLog_complexLocalMartingale_of_weakLimit hμ (glLogResidual θ z)
      (continuous_glLogResidual_joint θ z hz) (measurable_glLogResidual θ z hz)
      (glLogResidual_zero θ z) (fun n => (hFinite n (a n)).1 z hz)
  · exact glLog_complexLocalMartingale_of_weakLimit hμ (glLogCompensatedBracket θ z w)
      (continuous_glLogCompensatedBracket_joint θ z w hz hw)
      (measurable_glLogCompensatedBracket θ z w hz hw)
      (glLogCompensatedBracket_zero θ z w) (fun n => (hFinite n (a n)).2 z w hz hw)

end GLNSpde
