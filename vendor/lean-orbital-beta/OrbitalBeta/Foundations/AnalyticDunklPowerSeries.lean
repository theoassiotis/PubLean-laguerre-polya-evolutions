module

public import OrbitalBeta.Foundations.AnalyticSwapPolynomialCoefficients
public import OrbitalBeta.Foundations.AnalyticGermCoefficients

/-! Exact one-step Taylor jets of the actual analytic Dunkl operator, with
genuine power-series data for arbitrary analytic competitors. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Set
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem analyticPolynomialCoefficients_sum {ι : Type*} (s : Finset ι)
    (p : ι → FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) :
    analyticPolynomialCoefficients (∑ j ∈ s, p j) n =
      ∑ j ∈ s, analyticPolynomialCoefficients (p j) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply MvPolynomial.funext
    intro z
    simp [eval_analyticPolynomialCoefficients]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, analyticPolynomialCoefficients_add, Pi.add_apply, ih]

def analyticDunklPowerSeries (κ : ℝ) (i : σ)
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  analyticCoordinateDerivativeSeries p i+(κ : ℂ) •
    ∑ j ∈ Finset.univ.erase i, analyticSwapPowerSeries p i j

theorem hasFPowerSeriesOnBall_dunklAnalytic
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (κ : ℝ) (i : σ) :
    HasFPowerSeriesOnBall (dunklAnalytic κ i f) (analyticDunklPowerSeries κ i p) 0 r := by
  have hd : HasFPowerSeriesOnBall (fun z => fderiv ℂ f z (Pi.single i 1))
      (analyticCoordinateDerivativeSeries p i) 0 r := by
    exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : σ → ℂ)).comp_hasFPowerSeriesOnBall hf.fderiv
  have hsum (s : Finset σ) : HasFPowerSeriesOnBall
      (fun z => ∑ j ∈ s, analyticSwapDividedDifference i j f z)
      (∑ j ∈ s, analyticSwapPowerSeries p i j) 0 r := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (hasFPowerSeriesOnBall_const (𝕜 := ℂ)
        (c := (0:ℂ)) (e := (0 : σ → ℂ))).mono hf.r_pos le_top
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj, Pi.add_def] using
        (hasFPowerSeriesOnBall_analyticSwapDividedDifference hf i j).add ih
  exact (hd.add ((hsum (Finset.univ.erase i)).const_smul (c := (κ : ℂ)))).congr
    (fun _ _ => rfl)

theorem hasFPowerSeriesAt_dunklAnalytic
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hf : HasFPowerSeriesAt f p 0) (κ : ℝ) (i : σ) :
    HasFPowerSeriesAt (dunklAnalytic κ i f) (analyticDunklPowerSeries κ i p) 0 := by
  obtain ⟨r,hr⟩ := hf
  exact ⟨r,hasFPowerSeriesOnBall_dunklAnalytic hr κ i⟩

theorem analyticPolynomialCoefficients_analyticDunklPowerSeries
    (κ : ℝ) (i : σ) (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) :
    analyticPolynomialCoefficients (analyticDunklPowerSeries κ i p) n =
      dunklPolynomial (κ : ℂ) i (analyticPolynomialCoefficients p (n+1)) := by
  rw [analyticDunklPowerSeries, analyticPolynomialCoefficients_add,
    analyticPolynomialCoefficients_smul]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [analyticPolynomialCoefficients_coordinateDerivativeSeries,
    analyticPolynomialCoefficients_sum]
  simp_rw [analyticPolynomialCoefficients_analyticSwapPowerSeries]
  rw [dunklPolynomial_apply, MvPolynomial.smul_eq_C_mul]
  congr 1
  simp

end OrbitalBeta.Foundations
