module

public import OrbitalBeta.Foundations.DunklComplexSpectralTaylor
public import OrbitalBeta.Foundations.HomogeneousPolynomialMultilinear
public import OrbitalBeta.Foundations.AnalyticGermCoefficients
public import OrbitalBeta.Foundations.DunklKernelPowerSeries

/-! An actual infinite-radius multilinear power series for arbitrary COMPLEX
spectra at nonnegative REAL coupling. The radius is proved before the sum is
adopted as the kernel. No real-only derivative bound or analytic converse is
used, and no polynomial eigen-equation is asserted at this stage. -/
@[expose] public section
noncomputable section
open MvPolynomial Filter Set
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A complex homogeneous polynomial has the same finite coordinate-box
support bound as a real polynomial. -/
theorem card_support_complex_homogeneous_le (q : MvPolynomial σ ℂ) {n : ℕ}
    (hq : q.IsHomogeneous n) : q.support.card ≤ (n+1)^Fintype.card σ := by
  classical
  let f : {d // d ∈ q.support} → (σ → Fin (n+1)) := fun d i =>
    ⟨d.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i d.val).trans
      ((le_totalDegree d.property).trans hq.totalDegree_le))⟩
  have hf : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

theorem card_support_complex_homogeneous_le_geometric (q : MvPolynomial σ ℂ) {n : ℕ}
    (hq : q.IsHomogeneous n) : q.support.card ≤ (2^Fintype.card σ)^n := by
  calc
    _ ≤ (n+1)^Fintype.card σ := card_support_complex_homogeneous_le q hq
    _ ≤ (2^n)^Fintype.card σ := Nat.pow_le_pow_left (Nat.succ_le_of_lt n.lt_two_pow_self) _
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]

/-- The actual generic multilinear lift of each uniquely constructed coefficient. -/
def dunklComplexSpectralFormalSeries (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ := fun n =>
  homogeneousPolynomialMultilinear (dunklComplexSpectralTaylor κ hκ a n) n
    (dunklComplexSpectralTaylor_isHomogeneous κ hκ a n)

theorem dunklComplexSpectralFormalSeries_diagonal (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℂ) (n : ℕ) (z : σ → ℂ) :
    dunklComplexSpectralFormalSeries κ hκ a n (fun _ => z) =
      eval z (dunklComplexSpectralTaylor κ hκ a n) :=
  homogeneousPolynomialMultilinear_diagonal _ _ _ _

/-- The lift has a factorial majorant with no polarization-factorial loss. -/
theorem norm_dunklComplexSpectralFormalSeries_le (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℂ) (n : ℕ) :
    ‖dunklComplexSpectralFormalSeries κ hκ a n‖ ≤
      (((2 : ℝ)^Fintype.card σ)*complexSpectralSize a)^n/(n.factorial : ℝ) := by
  classical
  let q := dunklComplexSpectralTaylor κ hκ a n
  let B := complexSpectralSize a^n/(n.factorial : ℝ)
  have hB : 0 ≤ B := div_nonneg (pow_nonneg (complexSpectralSize_nonneg a) _) (by positivity)
  have hcoeff (d : σ →₀ ℕ) : ‖q.coeff d‖ ≤ B :=
    norm_coeff_dunklComplexSpectralTaylor_le κ hκ a n d
  have hcard : (q.support.card : ℝ) ≤ ((2 : ℝ)^Fintype.card σ)^n := by
    exact_mod_cast card_support_complex_homogeneous_le_geometric q
      (dunklComplexSpectralTaylor_isHomogeneous κ hκ a n)
  have hn := norm_homogeneousPolynomialMultilinear_le q n
    (dunklComplexSpectralTaylor_isHomogeneous κ hκ a n)
  change ‖dunklComplexSpectralFormalSeries κ hκ a n‖ ≤ _ at hn
  calc
    _ ≤ ∑ d ∈ q.support, ‖q.coeff d‖ := hn
    _ ≤ ∑ _d ∈ q.support, B := Finset.sum_le_sum fun d _ => hcoeff d
    _ = (q.support.card : ℝ)*B := by simp
    _ ≤ ((2 : ℝ)^Fintype.card σ)^n*B := mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by dsimp [B]; rw [mul_pow]; ring

/-- Infinite radius is established BEFORE defining the entire kernel sum. -/
theorem dunklComplexSpectralFormalSeries_radius (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    (dunklComplexSpectralFormalSeries κ hκ a).radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*complexSpectralSize a*(r : ℝ)))
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))]
  apply (mul_le_mul_of_nonneg_right (norm_dunklComplexSpectralFormalSeries_le κ hκ a n)
    (pow_nonneg r.coe_nonneg _)).trans_eq
  rw [mul_pow, mul_pow]
  ring

/-- The actual sum of the preceding PROVED infinite-radius formal series. -/
def dunklComplexSpectralKernel (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) : (σ → ℂ) → ℂ :=
  (dunklComplexSpectralFormalSeries κ hκ a).sum

theorem hasFPowerSeriesOnBall_dunklComplexSpectralKernel (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    HasFPowerSeriesOnBall (dunklComplexSpectralKernel κ hκ a)
      (dunklComplexSpectralFormalSeries κ hκ a) 0 ∞ := by
  have hpos : 0 < (dunklComplexSpectralFormalSeries κ hκ a).radius := by
    rw [dunklComplexSpectralFormalSeries_radius]
    simp
  have h := (dunklComplexSpectralFormalSeries κ hκ a).hasFPowerSeriesOnBall hpos
  simpa only [dunklComplexSpectralKernel, dunklComplexSpectralFormalSeries_radius] using h

theorem analyticOnNhd_dunklComplexSpectralKernel (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    AnalyticOnNhd ℂ (dunklComplexSpectralKernel κ hκ a) Set.univ := by
  intro z _hz
  exact (hasFPowerSeriesOnBall_dunklComplexSpectralKernel κ hκ a).analyticAt_of_mem (by simp)

/-- Extracting the constructed multilinear diagonals recovers the actual
complex-spectrum coefficient polynomials exactly. -/
theorem analyticPolynomialCoefficients_dunklComplexSpectralFormalSeries
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    analyticPolynomialCoefficients (dunklComplexSpectralFormalSeries κ hκ a) =
      dunklComplexSpectralTaylor κ hκ a := by
  funext n
  apply MvPolynomial.funext
  intro z
  rw [eval_analyticPolynomialCoefficients, dunklComplexSpectralFormalSeries_diagonal]

/-- The actual germ of the entire complex-spectrum kernel. -/
def dunklComplexSpectralKernelGerm (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    analyticGermSubmodule (σ := σ) :=
  analyticGermOfFunction (analyticOnNhd_dunklComplexSpectralKernel κ hκ a 0 (by simp))

@[simp] theorem coe_dunklComplexSpectralKernelGerm (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    (dunklComplexSpectralKernelGerm κ hκ a : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      (dunklComplexSpectralKernel κ hκ a : Germ (𝓝 (0 : σ → ℂ)) ℂ) := rfl

theorem analyticGermCoefficients_dunklComplexSpectralKernelGerm
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    analyticGermCoefficients (dunklComplexSpectralKernelGerm κ hκ a) =
      dunklComplexSpectralTaylor κ hκ a := by
  rw [analyticGermCoefficients_eq_of_hasFPowerSeriesAt _
    (hasFPowerSeriesOnBall_dunklComplexSpectralKernel κ hκ a).hasFPowerSeriesAt rfl]
  exact analyticPolynomialCoefficients_dunklComplexSpectralFormalSeries κ hκ a

@[simp] theorem dunklComplexSpectralKernel_zero_variables (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    dunklComplexSpectralKernel κ hκ a 0 = 1 := by
  have h := (hasFPowerSeriesOnBall_dunklComplexSpectralKernel κ hκ a).coeff_zero
    (fun _ => (0 : σ → ℂ))
  rw [dunklComplexSpectralFormalSeries_diagonal, dunklComplexSpectralTaylor_zero, map_one] at h
  exact h.symm

@[simp] theorem analyticGermValue_dunklComplexSpectralKernelGerm
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    analyticGermValue (dunklComplexSpectralKernelGerm κ hκ a) = 1 := by
  simp [dunklComplexSpectralKernelGerm]

/-- Actual evaluated coefficient sums converge to the actual entire kernel. -/
theorem hasSum_eval_dunklComplexSpectralTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a z : σ → ℂ) :
    HasSum (fun n => eval z (dunklComplexSpectralTaylor κ hκ a n))
      (dunklComplexSpectralKernel κ hκ a z) := by
  have h := hasSum_analyticPolynomialCoefficients_of_enorm_lt
    (hasFPowerSeriesOnBall_dunklComplexSpectralKernel κ hκ a) (z := z) (by simp)
  rwa [analyticPolynomialCoefficients_dunklComplexSpectralFormalSeries] at h

/-- For real spectra this entire construction is the previously constructed
actual joint Dunkl Taylor kernel, with all old definitions unchanged. -/
theorem dunklComplexSpectralKernel_of_real (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : dunklComplexSpectralKernel κ hκ (fun i => (a i : ℂ)) = dunklTaylorSum κ hκ a := by
  funext z
  have hnew := hasSum_eval_dunklComplexSpectralTaylor κ hκ (fun i => (a i : ℂ)) z
  have hterms : (fun n => eval z (dunklComplexSpectralTaylor κ hκ (fun i => (a i : ℂ)) n)) =
      fun n => dunklHomogeneousTaylorEval κ hκ a n z := by
    funext n
    rw [dunklComplexSpectralTaylor_of_real]
    change eval z (MvPolynomial.map Complex.ofRealHom _) = _
    rw [← eval₂_eq_eval_map]
    rfl
  rw [hterms] at hnew
  exact hnew.unique (summable_dunklHomogeneousTaylorEval κ hκ a z).hasSum

end OrbitalBeta.Foundations
