module

public import OrbitalBeta.Foundations.DunklImaginaryAxisBound
public import OrbitalBeta.Foundations.DunklTaylorParameterContinuity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Actual bounded spectral tests and integral transforms of the constructed
symmetric Dunkl Taylor candidate. These continuity and boundedness results do
not assert injectivity, positivity, orbital identification, or a Levy theorem. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators BoundedContinuousFunction
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual imaginary argument I*x, coordinatewise. -/
def imaginaryCoordinates (x : σ → ℝ) : σ → ℂ := fun i => Complex.I*(x i : ℂ)

omit [Fintype σ] [DecidableEq σ] in
theorem continuous_imaginaryCoordinates : Continuous (imaginaryCoordinates (σ := σ)) :=
  continuous_pi fun i => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem imaginaryCoordinates_zero : imaginaryCoordinates (0 : σ → ℝ) = 0 := by
  ext i
  simp [imaginaryCoordinates]

/-- Spectral continuity of the actual finite permutation average at a fixed
imaginary argument, including all repeated spectral coordinates. -/
theorem continuous_symmetricDunklTaylorSum_imaginary_spectrum
    (κ : ℝ) (hκ : 0 ≤ κ) (x : σ → ℝ) :
    Continuous (fun a : σ → ℝ => symmetricDunklTaylorSum κ hκ a (imaginaryCoordinates x)) := by
  unfold symmetricDunklTaylorSum
  apply continuous_const.mul
  apply continuous_finsetSum
  intro e _
  exact Continuous.comp
    (g := fun a : σ → ℝ => dunklTaylorSum κ hκ a (imaginaryCoordinates x))
    (f := fun a : σ → ℝ => a ∘ e)
    (continuous_spectral_dunklTaylorSum κ hκ (imaginaryCoordinates x))
    (continuous_pi fun i => continuous_apply (e i))

/-- The constructed imaginary-axis candidate as an actual bounded continuous
spectral test, bounded by one on the whole real spectral space. -/
def symmetricDunklImaginaryTest (κ : ℝ) (hκ : 0 ≤ κ) (x : σ → ℝ) : (σ → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun a => symmetricDunklTaylorSum κ hκ a (imaginaryCoordinates x))
    (continuous_symmetricDunklTaylorSum_imaginary_spectrum κ hκ x) 1
    (fun a => norm_symmetricDunklTaylorSum_imaginary_le_one κ hκ a x)

@[simp] theorem symmetricDunklImaginaryTest_apply (κ : ℝ) (hκ : 0 ≤ κ)
    (x a : σ → ℝ) :
    symmetricDunklImaginaryTest κ hκ x a = symmetricDunklTaylorSum κ hκ a (imaginaryCoordinates x) := rfl

theorem norm_symmetricDunklImaginaryTest_le_one (κ : ℝ) (hκ : 0 ≤ κ) (x : σ → ℝ) :
    ‖symmetricDunklImaginaryTest κ hκ x‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr
    (fun a => norm_symmetricDunklTaylorSum_imaginary_le_one κ hκ a x)

@[simp] theorem symmetricDunklImaginaryTest_zero (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    symmetricDunklImaginaryTest κ hκ (0 : σ → ℝ) a = 1 := by
  rw [symmetricDunklImaginaryTest_apply, imaginaryCoordinates_zero,
    symmetricDunklTaylorSum_zero_variables]

/-- The actual integral transform of the constructed symmetric candidate. -/
def symmetricDunklTransform (κ : ℝ) (hκ : 0 ≤ κ) (μ : Measure (σ → ℝ)) (x : σ → ℝ) : ℂ :=
  ∫ a, symmetricDunklImaginaryTest κ hκ x a ∂μ

/-- The integral really is the actual finite-average candidate at I*x. -/
theorem symmetricDunklTransform_eq_integral (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : Measure (σ → ℝ)) (x : σ → ℝ) :
    symmetricDunklTransform κ hκ μ x =
      ∫ a, symmetricDunklTaylorSum κ hκ a (fun i => Complex.I*(x i : ℂ)) ∂μ := rfl

theorem integrable_symmetricDunklImaginaryTest (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : Measure (σ → ℝ)) [IsFiniteMeasure μ] (x : σ → ℝ) :
    Integrable (symmetricDunklImaginaryTest κ hκ x) μ :=
  BoundedContinuousFunction.integrable μ _

theorem norm_symmetricDunklTransform_le_mass (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : Measure (σ → ℝ)) [IsFiniteMeasure μ] (x : σ → ℝ) :
    ‖symmetricDunklTransform κ hκ μ x‖ ≤ μ.real univ := by
  apply (norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (ae_of_all μ fun a => norm_symmetricDunklTaylorSum_imaginary_le_one κ hκ a x)).trans_eq
  exact one_mul _

theorem norm_symmetricDunklTransform_probability_le_one (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ProbabilityMeasure (σ → ℝ)) (x : σ → ℝ) :
    ‖symmetricDunklTransform κ hκ (μ : Measure (σ → ℝ)) x‖ ≤ 1 := by
  simpa using norm_symmetricDunklTransform_le_mass κ hκ (μ : Measure (σ → ℝ)) x

@[simp] theorem symmetricDunklTransform_probability_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ProbabilityMeasure (σ → ℝ)) :
    symmetricDunklTransform κ hκ (μ : Measure (σ → ℝ)) 0 = 1 := by
  simp [symmetricDunklTransform]

/-- Weak convergence of probability measures implies convergence of every
actual candidate transform value. -/
theorem tendsto_symmetricDunklTransform_probability {ι : Type*} {l : Filter ι}
    (κ : ℝ) (hκ : 0 ≤ κ) {μs : ι → ProbabilityMeasure (σ → ℝ)}
    {μ : ProbabilityMeasure (σ → ℝ)} (hμ : Tendsto μs l (𝓝 μ)) (x : σ → ℝ) :
    Tendsto (fun r => symmetricDunklTransform κ hκ (μs r : Measure (σ → ℝ)) x) l
      (𝓝 (symmetricDunklTransform κ hκ (μ : Measure (σ → ℝ)) x)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (symmetricDunklImaginaryTest κ hκ x)

/-- The transform value is a continuous function of the probability measure
in its actual weak topology. -/
theorem continuous_symmetricDunklTransform_probability (κ : ℝ) (hκ : 0 ≤ κ) (x : σ → ℝ) :
    Continuous (fun μ : ProbabilityMeasure (σ → ℝ) =>
      symmetricDunklTransform κ hκ (μ : Measure (σ → ℝ)) x) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact tendsto_symmetricDunklTransform_probability κ hκ tendsto_id x

/-- For each fixed spectral point, the actual imaginary test is continuous
in all real argument coordinates. -/
theorem continuous_symmetricDunklImaginaryTest_argument (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    Continuous (fun x : σ → ℝ => symmetricDunklImaginaryTest κ hκ x a) := by
  exact Continuous.comp
    (g := symmetricDunklTaylorSum κ hκ a) (f := imaginaryCoordinates)
    (differentiable_symmetricDunklTaylorSum κ hκ a).continuous continuous_imaginaryCoordinates

/-- Dominated convergence gives continuity of the actual transform in its
real argument, for every finite spectral measure. -/
theorem continuous_symmetricDunklTransform (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : Measure (σ → ℝ)) [IsFiniteMeasure μ] :
    Continuous (symmetricDunklTransform κ hκ μ) := by
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro x
    exact (symmetricDunklImaginaryTest κ hκ x).continuous.measurable.aestronglyMeasurable
  · intro x
    exact ae_of_all μ fun a => norm_symmetricDunklTaylorSum_imaginary_le_one κ hκ a x
  · exact integrable_const 1
  · exact ae_of_all μ fun a => continuous_symmetricDunklImaginaryTest_argument κ hκ a

end OrbitalBeta.Foundations
