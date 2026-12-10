module

public import InterlacingDiffusions.Analysis.YWModulus
public import InterlacingDiffusions.Stochastic.YamadaWatanabe

/-! Exact assembly of the general continuous-curvature construction into the
YW comparison interface. The sequence of continuous normalized densities is
an explicit analytic input at this intermediate stage. Its existence from
the source reciprocal-divergence condition is not asserted here. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis

/-- An analytic curvature sequence, before taking its two actual primitives.
No noise coefficient, stochastic estimate or absolute-value test occurs in
this record. Existence from `YWModulusData` is a separate obligation. -/
structure YWCurvatureSequence (ρ : ℝ → ℝ) where
  curvature : ℕ → YWCurvature
  radius_tendsto : Tendsto (fun n => ((curvature n).radius : ℝ)) atTop (𝓝 0)
  budget : ℕ → ℝ≥0
  budget_tendsto : Tendsto (fun n => (budget n : ℝ)) atTop (𝓝 0)
  weighted_bound : ∀ n t, 0 < t → (curvature n).density t * ρ t ≤ (budget n : ℝ)

/-- A choice of a finite bound proved from continuity and compact support. -/
def YWCurvature.curvatureBound (K : YWCurvature) : ℝ≥0 :=
  Classical.choose K.exists_curvature_bound

lemma YWCurvature.curvatureBound_spec (K : YWCurvature) (x : ℝ) :
    ‖iteratedDeriv 2 K.test x‖ ≤ (K.curvatureBound : ℝ) :=
  Classical.choose_spec K.exists_curvature_bound x

/-- Actual construction of the comparison test family from continuous
normalized curvature densities. This adapter is valid for arbitrary ρ and
the stated squared noise modulus, including its literal constant c. -/
def YWCurvatureSequence.toTestFamilyOn {ρ : ℝ → ℝ} (K : YWCurvatureSequence ρ)
    (σ : ℝ → ℝ) (D : Set ℝ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y) ^ 2 ≤ (c : ℝ) * ρ |x - y|) :
    Stochastic.YWTestFamilyOn σ D where
  test n := (K.curvature n).test
  smooth n := (K.curvature n).contDiff_test
  zero n := (K.curvature n).test_zero
  slope_bound n x := by
    rw [(K.curvature n).deriv_test]
    exact (K.curvature n).slope_abs_le_one x
  slope_neg n x hx := by
    rw [(K.curvature n).deriv_test]
    exact (K.curvature n).slope_nonpos x hx
  slope_pos n x hx := by
    rw [(K.curvature n).deriv_test]
    exact (K.curvature n).slope_nonneg x hx
  curvature_bound n := (K.curvature n).curvatureBound
  curvature_norm n x := (K.curvature n).curvatureBound_spec x
  error n := (K.curvature n).radius
  error_tendsto := K.radius_tendsto
  approximate n x := (K.curvature n).test_bounds x
  correction n := c * K.budget n / 2
  correction_tendsto := by
    simpa using (tendsto_const_nhds.mul K.budget_tendsto).div_const 2
  curvature_noise n x hx y hy := by
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat] using
      (K.curvature n).curvature_noise_bound_on ρ σ D (c : ℝ) (K.budget n : ℝ)
        c.coe_nonneg (K.budget n).coe_nonneg (K.weighted_bound n) hnoise x hx y hy

/-- Real-line specialization of `toTestFamilyOn`. -/
def YWCurvatureSequence.toTestFamily {ρ : ℝ → ℝ} (K : YWCurvatureSequence ρ)
    (σ : ℝ → ℝ) (c : ℝ≥0)
    (hnoise : ∀ x y, x ≠ y → (σ x - σ y) ^ 2 ≤ (c : ℝ) * ρ |x - y|) :
    Stochastic.YWTestFamily σ :=
  K.toTestFamilyOn σ univ c (fun x _ y _ hxy => hnoise x y hxy)

end InterlacingDiffusions.Analysis
