module

public import LaguerrePolyaEvolutions.SignedDualEndpoints
public import GLNSpde.Finite.LogDoobDensity
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar moments and full Vandermonde normalization for the mixed-sign dual
of Assiotis–Li, arXiv:2611.08073v1, (39)–(40). The scalar geometric Brownian
motion has diffusion √2 x and drift −2(a+n−1)x. The determinant identities
here concern its actual signed scalar density. Identification with a killed
path law and the global weak SDE construction are separate obligations. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set InterlacingDiffusions
open scoped BigOperators NNReal ENNReal
namespace LaguerrePolyaEvolutions
open GLNSpde GLNSpde.Draft

/-- The independent scalar drift before the full Vandermonde transform. -/
def signedDualScalarDrift (a : ℝ) (n : ℕ) : ℝ := -2 * (a + n - 1)

/-- The monomial eigenvalue of `x²∂² − 2(a+n−1)x∂`. -/
def signedDualPowerRate (a : ℝ) (n j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) - 1) + signedDualScalarDrift a n * j

/-- The full Vandermonde eigenvalue, independent of the number of negative coordinates. -/
def signedDualVandermondeRate (a : ℝ) (n : ℕ) : ℝ :=
  2 * glVandermondeRate (-2*a) n

theorem signedDualScalarDrift_eq (a : ℝ) (n : ℕ) :
    signedDualScalarDrift a n = 2 * glGeometricDrift (-2*a) n := by
  unfold signedDualScalarDrift glGeometricDrift
  ring

theorem signedDualPowerRate_eq (a : ℝ) (n j : ℕ) :
    signedDualPowerRate a n j = 2 * glPowerRate (-2*a) n j := by
  unfold signedDualPowerRate glPowerRate
  rw [signedDualScalarDrift_eq]
  ring

theorem sum_signedDualPowerRate (a : ℝ) (n : ℕ) :
    (∑ j : Fin n, signedDualPowerRate a n j) = signedDualVandermondeRate a n := by
  simp_rw [signedDualPowerRate_eq, ← Finset.mul_sum, sum_glPowerRate]
  rfl

theorem signedDualVandermondeRate_eq (a : ℝ) (n : ℕ) :
    signedDualVandermondeRate a n =
      -(n : ℝ) * ((n : ℝ) - 1) * (3*a + 2*(n : ℝ) - 1) / 3 := by
  unfold signedDualVandermondeRate glVandermondeRate
  ring

/-- Factoring moment eigenvalues from the full Vandermonde determinant works
for arbitrary real starts, with either sign and without a chamber assumption. -/
theorem det_signedDual_power_moments (a : ℝ) (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    Matrix.det (fun i (j : Fin n) => x i ^ j.val * Real.exp (signedDualPowerRate a n j * t)) =
      Real.exp (signedDualVandermondeRate a n * t) * vandermonde x := by
  simpa only [vandermonde, signedDualPowerRate_eq, signedDualVandermondeRate, mul_assoc,
    mul_left_comm (2 : ℝ), mul_comm (2 : ℝ)] using
    det_glGeometric_power_moments (-2*a) n (2*t) x

/-- The lognormal density on the positive half line, including its Jacobian. -/
def positiveLognormalDensity (m : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  (Ioi 0).indicator (fun y => y⁻¹ * gaussianPDFReal m v (Real.log y)) y

private theorem integrable_gaussian_exp_pow (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (j : ℕ) :
    Integrable (fun y => gaussianPDFReal m v y * Real.exp y ^ j) := by
  have h := integrable_exp_mul_gaussianReal (μ := m) (v := v) (j : ℝ)
  rw [gaussianReal_of_var_ne_zero m hv] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp h
  simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m v _),
    smul_eq_mul, Real.exp_nat_mul] using h'

private theorem integral_gaussian_exp_pow (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (j : ℕ) :
    (∫ y, gaussianPDFReal m v y * Real.exp y ^ j) =
      Real.exp ((j : ℝ)*m + (v : ℝ)*(j : ℝ)^2/2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) (j : ℝ)
  unfold mgf at h
  rw [integral_gaussianReal_eq_integral_smul hv] at h
  simpa only [smul_eq_mul, Real.exp_nat_mul, mul_comm m] using h

private theorem positiveLognormal_pow_eq (m : ℝ) (v : ℝ≥0) (j : ℕ) :
    (fun y => positiveLognormalDensity m v y * y^j) =
      (Ioi 0).indicator (fun y => y⁻¹ * (gaussianPDFReal m v (Real.log y) * Real.exp (Real.log y)^j)) := by
  funext y
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · simp only [positiveLognormalDensity, indicator_of_mem hy, Real.exp_log hy]
    ring
  · simp only [positiveLognormalDensity, indicator_of_notMem hy, zero_mul]

theorem integrable_positiveLognormalDensity_pow (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (j : ℕ) :
    Integrable (fun y => positiveLognormalDensity m v y * y^j) := by
  rw [positiveLognormal_pow_eq, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_comp_log_Ioi_zero _).mpr (integrable_gaussian_exp_pow m v hv j)

theorem integral_positiveLognormalDensity_pow (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (j : ℕ) :
    (∫ y, positiveLognormalDensity m v y * y^j) =
      Real.exp ((j : ℝ)*m + (v : ℝ)*(j : ℝ)^2/2) := by
  rw [positiveLognormal_pow_eq, integral_indicator measurableSet_Ioi]
  change (∫ y in Ioi (0 : ℝ), y⁻¹ •
    (gaussianPDFReal m v (Real.log y) * Real.exp (Real.log y)^j)) = _
  rw [integral_comp_log_Ioi_zero (fun z => gaussianPDFReal m v z * Real.exp z^j)]
  exact integral_gaussian_exp_pow m v hv j

/-- The actual sign-preserving scalar transition density in (39). Its two
half-line components are lognormal densities reflected about zero. -/
def signedDualScalarDensity (a : ℝ) (n : ℕ) (t : ℝ≥0) (x y : ℝ) : ℝ :=
  if x < 0 then positiveLognormalDensity (Real.log |x| + 2*glLogDrift (-2*a) n*t) (2*t) (-y)
  else positiveLognormalDensity (Real.log |x| + 2*glLogDrift (-2*a) n*t) (2*t) y

private theorem integrable_reflected_positiveLognormal_pow (m : ℝ) (v : ℝ≥0)
    (hv : v ≠ 0) (j : ℕ) : Integrable (fun y => positiveLognormalDensity m v (-y) * y^j) := by
  have h := (integrable_positiveLognormalDensity_pow m v hv j).comp_neg
  have he : (fun y => positiveLognormalDensity m v (-y) * y^j) =
      fun y => (-1 : ℝ)^j * (positiveLognormalDensity m v (-y) * (-y)^j) := by
    funext y
    rw [neg_pow y j]
    calc
      _ = ((-1 : ℝ)^j * (-1 : ℝ)^j) * (positiveLognormalDensity m v (-y) * y^j) := by
        rw [← mul_pow]
        norm_num
      _ = _ := by ring
  rw [he]
  exact h.const_mul _

private theorem integral_reflected_positiveLognormal_pow (m : ℝ) (v : ℝ≥0)
    (hv : v ≠ 0) (j : ℕ) :
    (∫ y, positiveLognormalDensity m v (-y) * y^j) =
      (-1 : ℝ)^j * Real.exp ((j : ℝ)*m + (v : ℝ)*(j : ℝ)^2/2) := by
  have hh := integral_neg_eq_self (fun y => positiveLognormalDensity m v (-y) * y^j) volume
  rw [← hh]
  simp only [neg_neg]
  have he : (fun y => positiveLognormalDensity m v y * (-y)^j) =
      fun y => (-1 : ℝ)^j * (positiveLognormalDensity m v y * y^j) := by
    funext y
    rw [neg_pow y j]
    ring
  rw [he, integral_const_mul, integral_positiveLognormalDensity_pow m v hv j]

/-- All scalar polynomial moments are integrable for every nonzero signed start. -/
theorem integrable_signedDualScalarDensity_pow (a : ℝ) (n : ℕ) (t : ℝ≥0)
    (ht : t ≠ 0) (x : ℝ) (j : ℕ) :
    Integrable (fun y => signedDualScalarDensity a n t x y * y^j) := by
  have hv : (2*t : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) ht
  unfold signedDualScalarDensity
  split_ifs
  · exact integrable_reflected_positiveLognormal_pow _ _ hv j
  · exact integrable_positiveLognormalDensity_pow _ _ hv j

/-- The signed scalar semigroup has the exact monomial eigenrelation used in
(40), including odd powers on the negative half line. -/
theorem integral_signedDualScalarDensity_pow (a : ℝ) (n : ℕ) (t : ℝ≥0)
    (ht : t ≠ 0) (x : ℝ) (hx : x ≠ 0) (j : ℕ) :
    (∫ y, signedDualScalarDensity a n t x y * y^j) =
      x^j * Real.exp (signedDualPowerRate a n j * t) := by
  have hv : (2*t : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) ht
  have he : Real.exp ((j : ℝ)*(Real.log |x| + 2*glLogDrift (-2*a) n*t) +
      ((2*t : ℝ≥0) : ℝ)*(j : ℝ)^2/2) = |x|^j * Real.exp (signedDualPowerRate a n j*t) := by
    have hp : Real.exp ((j : ℝ)*Real.log |x|) = |x|^j := by
      rw [Real.exp_nat_mul, Real.exp_log (abs_pos.mpr hx)]
    rw [← hp, ← Real.exp_add]
    congr 1
    rw [signedDualPowerRate_eq, glPowerRate, glLogDrift_eq]
    push_cast
    ring
  unfold signedDualScalarDensity
  by_cases hn : x < 0
  · simp only [hn, ite_true]
    rw [integral_reflected_positiveLognormal_pow _ _ hv, he]
    rw [← mul_assoc, ← mul_pow, abs_of_neg hn]
    congr 1
    ring
  · simp only [hn, ite_false]
    rw [integral_positiveLognormalDensity_pow _ _ hv, he, abs_of_nonneg (le_of_not_gt hn)]

/-- Ordered Andréief and the scalar moments give the full Vandermonde mass.
This is an actual Lebesgue integral identity for the signed scalar density. -/
theorem integral_signedDual_determinant_vandermonde (a : ℝ) {n : ℕ} (t : ℝ≥0)
    (ht : t ≠ 0) (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      determinantKernel (signedDualScalarDensity a n t) x y * vandermonde y) =
      Real.exp (signedDualVandermondeRate a n * t) * vandermonde x := by
  have h := integral_ordered_andreief volume
    (fun i y => signedDualScalarDensity a n t (x i) y) (fun j y => y^j.val)
    (fun i j => integrable_signedDualScalarDensity_pow a n t ht (x i) j.val)
  have hdet (y : Fin n → ℝ) : (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [integral_signedDualScalarDensity_pow a n t ht _ (hx _) _] at h
  change _ = Matrix.det (fun i (j : Fin n) => x i ^ j.val * Real.exp (signedDualPowerRate a n j * t)) at h
  rw [det_signedDual_power_moments] at h
  simpa only [hdet, determinantKernel, volume_pi] using h

theorem integrableOn_signedDual_determinant_vandermonde (a : ℝ) {n : ℕ} (t : ℝ≥0)
    (ht : t ≠ 0) (x : Fin n → ℝ) :
    IntegrableOn (fun y : Fin n → ℝ =>
      determinantKernel (signedDualScalarDensity a n t) x y * vandermonde y) (strictChamber n) := by
  have h := integrableOn_ordered_andreief volume
    (fun i y => signedDualScalarDensity a n t (x i) y) (fun j y => y^j.val)
    (fun i j => integrable_signedDualScalarDensity_pow a n t ht (x i) j.val)
  have hdet (y : Fin n → ℝ) : (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simpa only [hdet, determinantKernel, volume_pi] using h

/-- The scalar density is nonnegative. -/
theorem signedDualScalarDensity_nonneg (a : ℝ) (n : ℕ) (t : ℝ≥0) (x y : ℝ) :
    0 ≤ signedDualScalarDensity a n t x y := by
  have hp (m : ℝ) (v : ℝ≥0) (z : ℝ) : 0 ≤ positiveLognormalDensity m v z := by
    by_cases hz : 0 < z
    · simp only [positiveLognormalDensity, indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
      exact mul_nonneg (inv_nonneg.mpr hz.le) (gaussianPDFReal_nonneg _ _ _)
    · simp only [positiveLognormalDensity, indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz), le_refl]
  unfold signedDualScalarDensity
  split_ifs <;> exact hp _ _ _

private theorem positiveLognormalDensity_pos_support {m : ℝ} {v : ℝ≥0} {y : ℝ}
    (h : positiveLognormalDensity m v y ≠ 0) : 0 < y := by
  by_contra hn
  exact h (indicator_of_notMem hn _)

/-- A nonzero transition entry preserves the strict sign of its start. -/
theorem signedDualScalarDensity_sign {a : ℝ} {n : ℕ} {t : ℝ≥0} {x y : ℝ}
    (hx : x ≠ 0) (hp : signedDualScalarDensity a n t x y ≠ 0) :
    Real.sign x = Real.sign y := by
  unfold signedDualScalarDensity at hp
  by_cases hn : x < 0
  · rw [ite_eq_left hn] at hp
    have hy : y < 0 := neg_pos.mp (positiveLognormalDensity_pos_support hp)
    rw [Real.sign_of_neg hn, Real.sign_of_neg hy]
  · rw [ite_eq_right hn] at hp
    have hy := positiveLognormalDensity_pos_support hp
    have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hx)
    rw [Real.sign_of_pos hxpos, Real.sign_of_pos hy]

private theorem monotone_real_sign : Monotone Real.sign := by
  intro x y hxy
  unfold Real.sign
  split_ifs <;> linarith

private theorem sign_eq_neg_one_iff (y : ℝ) : Real.sign y = -1 ↔ y < 0 := by
  constructor
  · intro hs
    rcases lt_trichotomy y 0 with hn | hz | hp
    · exact hn
    · subst y
      norm_num at hs
    · rw [Real.sign_of_pos hp] at hs
      norm_num at hs
  · exact Real.sign_of_neg

private theorem sign_eq_one_iff (y : ℝ) : Real.sign y = 1 ↔ 0 < y := by
  constructor
  · intro hs
    rcases lt_trichotomy y 0 with hn | hz | hp
    · rw [Real.sign_of_neg hn] at hs
      norm_num at hs
    · subst y
      norm_num at hs
    · exact hp
  · exact Real.sign_of_pos

/-- On an increasing terminal row, the transition determinant vanishes unless
the terminal row has exactly the prescribed number of negative coordinates.
This includes zero terminal coordinates and both empty-block endpoints. -/
theorem signedDual_determinant_eq_zero_off_chamber (a : ℝ) {n : ℕ} (t : ℝ≥0)
    {ℓ : Fin (n+1)} {x : Fin n → ℝ} (hx : x ∈ signedDualChamber ℓ)
    {y : Fin n → ℝ} (hy : StrictMono y) (hyn : y ∉ signedDualChamber ℓ) :
    determinantKernel (signedDualScalarDensity a n t) x y = 0 := by
  unfold determinantKernel
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hp : (∏ i : Fin n, signedDualScalarDensity a n t (x (σ i)) (y i)) = 0
  · simp only [Matrix.of_apply, hp, mul_zero]
  · have hentry (i : Fin n) : signedDualScalarDensity a n t (x (σ i)) (y i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
    have hs (i : Fin n) : Real.sign (x (σ i)) = Real.sign (y i) :=
      signedDualScalarDensity_sign (signedDualChamber_ne_zero hx (σ i)) (hentry i)
    have hσ : Monotone ((fun i => Real.sign (x i)) ∘ σ) := by
      simpa only [Function.comp_def, hs] using monotone_real_sign.comp hy.monotone
    have hid : Monotone ((fun i => Real.sign (x i)) ∘ Equiv.refl (Fin n)) :=
      monotone_real_sign.comp hx.1.monotone
    have he := Tuple.unique_monotone hσ hid
    have hxy (i : Fin n) : Real.sign (y i) = Real.sign (x i) := by
      rw [← hs i]
      exact congrFun he i
    exfalso
    apply hyn
    refine ⟨hy, fun i hi => ?_, fun i hi => ?_⟩
    · apply (sign_eq_neg_one_iff _).mp
      rw [hxy, Real.sign_of_neg (hx.2.1 i hi)]
    · apply (sign_eq_one_iff _).mp
      rw [hxy, Real.sign_of_pos (hx.2.2 i hi)]

/-- The full Vandermonde normalization on the exact mixed sign chamber in
(40). Only the actual scalar transition density and checked ordered Andréief
are used; no killed-process or SDE existence premise is introduced. -/
theorem integral_signedDual_chamber_determinant_vandermonde (a : ℝ) {n : ℕ} (t : ℝ≥0)
    (ht : t ≠ 0) {ℓ : Fin (n+1)} {x : Fin n → ℝ} (hx : x ∈ signedDualChamber ℓ) :
    (∫ y : Fin n → ℝ in signedDualChamber ℓ,
      determinantKernel (signedDualScalarDensity a n t) x y * vandermonde y) =
      Real.exp (signedDualVandermondeRate a n * t) * vandermonde x := by
  have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_strictChamber n) (show signedDualChamber ℓ ⊆ strictChamber n from fun _ h => h.1)
    (f := fun y => determinantKernel (signedDualScalarDensity a n t) x y * vandermonde y)
    (μ := (volume : Measure (Fin n → ℝ))) (fun y hy => by
      rw [signedDual_determinant_eq_zero_off_chamber a t hx hy.1 hy.2, zero_mul])
  rw [← he]
  exact integral_signedDual_determinant_vandermonde a t ht x (signedDualChamber_ne_zero hx)

/-- Scalar lognormal densities are measurable. -/
theorem measurable_positiveLognormalDensity (m : ℝ) (v : ℝ≥0) :
    Measurable (positiveLognormalDensity m v) := by
  unfold positiveLognormalDensity
  exact (measurable_inv.mul ((measurable_gaussianPDFReal m v).comp Real.measurable_log)).indicator
    measurableSet_Ioi

theorem positiveLognormalDensity_nonneg (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    0 ≤ positiveLognormalDensity m v y := by
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [positiveLognormalDensity, indicator_of_mem hy]
    exact mul_nonneg (inv_nonneg.mpr hy.le) (gaussianPDFReal_nonneg _ _ _)
  · rw [positiveLognormalDensity, indicator_of_notMem hy]

/-- The lognormal change of variables for an arbitrary real test. -/
theorem integral_positiveLognormalDensity_mul (m : ℝ) (v : ℝ≥0) (f : ℝ → ℝ) :
    (∫ y, positiveLognormalDensity m v y * f y) =
      ∫ z, gaussianPDFReal m v z * f (Real.exp z) := by
  have he : (fun y => positiveLognormalDensity m v y * f y) =
      (Ioi 0).indicator (fun y => y⁻¹ * (gaussianPDFReal m v (Real.log y) * f (Real.exp (Real.log y)))) := by
    funext y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [positiveLognormalDensity, indicator_of_mem hy, Real.exp_log hy]
      ring
    · simp only [positiveLognormalDensity, indicator_of_notMem hy, zero_mul]
  rw [he, integral_indicator measurableSet_Ioi]
  exact integral_comp_log_Ioi_zero (fun z => gaussianPDFReal m v z * f (Real.exp z))

/-- The actual exponential image of a nondegenerate Gaussian has the stated
positive lognormal density, as equality of measures. -/
theorem gaussianReal_map_exp_eq_positiveLognormal (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).map Real.exp =
      volume.withDensity (fun y => ENNReal.ofReal (positiveLognormalDensity m v y)) := by
  have hqi : Integrable (positiveLognormalDensity m v) := by
    simpa only [pow_zero, mul_one] using integrable_positiveLognormalDensity_pow m v hv 0
  have hqm := measurable_positiveLognormalDensity m v
  have hqn := positiveLognormalDensity_nonneg m v
  let : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (positiveLognormalDensity m v y))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hqm.aestronglyMeasurable
      (ae_of_all _ hqn)).mpr hqi)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map Real.continuous_exp.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul hv,
    integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hqn _), smul_eq_mul]
  exact (integral_positiveLognormalDensity_mul m v f).symm

private theorem gaussianReal_map_neg_exp_eq (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).map (fun r => -Real.exp r) =
      volume.withDensity (fun y => ENNReal.ofReal (positiveLognormalDensity m v (-y))) := by
  have hqi : Integrable (fun y => positiveLognormalDensity m v (-y)) := by
    simpa only [pow_zero, mul_one] using integrable_reflected_positiveLognormal_pow m v hv 0
  have hqm : Measurable (fun y : ℝ => positiveLognormalDensity m v (-y)) :=
    (measurable_positiveLognormalDensity m v).comp measurable_neg
  have hqn (y : ℝ) := positiveLognormalDensity_nonneg m v (-y)
  let : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (positiveLognormalDensity m v (-y)))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hqm.aestronglyMeasurable
      (ae_of_all _ hqn)).mpr hqi)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hneg : Measurable (fun r : ℝ => -Real.exp r) := by fun_prop
  rw [integral_map hneg.aemeasurable f.continuous.aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul hv,
    integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hqn _), smul_eq_mul]
  have he := integral_neg_eq_self (fun y => positiveLognormalDensity m v (-y) * f y) volume
  simp only [neg_neg] at he
  rw [← he, integral_positiveLognormalDensity_mul]

/-- The signed density is precisely the transition law of the actual scalar
geometric Brownian coordinate, on any supplied probability space. -/
theorem signedDualScalar_hasLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (a : ℝ) (n : ℕ) (t : ℝ≥0) (ht : t ≠ 0) (x : ℝ) (hx : x ≠ 0) {G : Ω → ℝ}
    (hG : HasLaw G (gaussianReal (2*glLogDrift (-2*a) n*t) (2*t)) P) :
    HasLaw (fun ω => x * Real.exp (G ω))
      (volume.withDensity (fun y => ENNReal.ofReal (signedDualScalarDensity a n t x y))) P := by
  have hv : (2*t : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) ht
  let m := Real.log |x| + 2*glLogDrift (-2*a) n*t
  have hL : HasLaw (fun ω => Real.log |x| + G ω) (gaussianReal m (2*t)) P := by
    simpa only [m, add_comm] using gaussianReal_const_add hG (Real.log |x|)
  by_cases hn : x < 0
  · have hf : HasLaw (fun r => -Real.exp r)
        (volume.withDensity (fun y => ENNReal.ofReal (positiveLognormalDensity m (2*t) (-y))))
        (gaussianReal m (2*t)) :=
      ⟨Real.continuous_exp.neg.measurable.aemeasurable, gaussianReal_map_neg_exp_eq m (2*t) hv⟩
    have hh := HasLaw.comp hf hL
    have he : (fun ω => x * Real.exp (G ω)) =
        (fun r => -Real.exp r) ∘ (fun ω => Real.log |x| + G ω) := by
      funext ω
      change x * Real.exp (G ω) = -Real.exp (Real.log |x| + G ω)
      rw [Real.exp_add, Real.exp_log (abs_pos.mpr hx), abs_of_neg hn]
      ring
    rw [he]
    simpa only [signedDualScalarDensity, hn, ite_true, m] using hh
  · have hf : HasLaw Real.exp
        (volume.withDensity (fun y => ENNReal.ofReal (positiveLognormalDensity m (2*t) y)))
        (gaussianReal m (2*t)) :=
      ⟨Real.continuous_exp.measurable.aemeasurable, gaussianReal_map_exp_eq_positiveLognormal m (2*t) hv⟩
    have hh := HasLaw.comp hf hL
    have he : (fun ω => x * Real.exp (G ω)) = Real.exp ∘ (fun ω => Real.log |x| + G ω) := by
      funext ω
      change x * Real.exp (G ω) = Real.exp (Real.log |x| + G ω)
      rw [Real.exp_add, Real.exp_log (abs_pos.mpr hx), abs_of_nonneg (le_of_not_gt hn)]
    rw [he]
    simpa only [signedDualScalarDensity, hn, ite_false, m] using hh

/-- The monomial formula also applies directly to an actual Gaussian-driven
scalar coordinate, without passing through its density. -/
theorem signedDualGeometric_power_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (a : ℝ) (n : ℕ) (t : ℝ≥0) (x : ℝ) (j : ℕ) {G : Ω → ℝ}
    (hG : HasLaw G (gaussianReal (2*glLogDrift (-2*a) n*t) (2*t)) P) :
    (∫ ω, (x * Real.exp (G ω))^j ∂P) =
      x^j * Real.exp (signedDualPowerRate a n j*t) := by
  have hm : glLogDrift (-2*a) n*(2*t : ℝ≥0) = 2*glLogDrift (-2*a) n*t := by
    push_cast
    ring
  have hg : HasLaw G (gaussianReal (glLogDrift (-2*a) n*(2*t : ℝ≥0)) (2*t)) P := by
    rw [hm]
    exact hG
  have h := glGeometric_power_moment (-2*a) n (2*t) x j hg
  have he : glPowerRate (-2*a) n j * ((2*t : ℝ≥0) : ℝ) = signedDualPowerRate a n j*t := by
    rw [signedDualPowerRate_eq]
    push_cast
    ring
  simpa only [he] using h

/-- The normalized full Vandermonde transform density. Positivity and its
identification with a killed law are not asserted by this definition. -/
def signedDualDoobDensity (a : ℝ) {n : ℕ} (t : ℝ≥0) (x y : Fin n → ℝ) : ℝ :=
  (Real.exp (signedDualVandermondeRate a n*t) * vandermonde x)⁻¹ *
    (determinantKernel (signedDualScalarDensity a n t) x y * vandermonde y)

/-- The full Vandermonde transform has actual total mass one on each strict
mixed chamber. This is the normalization part of (39)–(40). -/
theorem integral_signedDualDoobDensity_eq_one (a : ℝ) {n : ℕ} (t : ℝ≥0) (ht : t ≠ 0)
    {ℓ : Fin (n+1)} {x : Fin n → ℝ} (hx : x ∈ signedDualChamber ℓ) :
    (∫ y : Fin n → ℝ in signedDualChamber ℓ, signedDualDoobDensity a t x y) = 1 := by
  unfold signedDualDoobDensity
  rw [integral_const_mul,
    integral_signedDual_chamber_determinant_vandermonde a t ht hx]
  exact inv_mul_cancel₀ (mul_pos (Real.exp_pos _) (vandermonde_pos hx.1)).ne'

theorem integrableOn_signedDualDoobDensity (a : ℝ) {n : ℕ} (t : ℝ≥0) (ht : t ≠ 0)
    (ℓ : Fin (n+1)) (x : Fin n → ℝ) :
    IntegrableOn (signedDualDoobDensity a t x) (signedDualChamber ℓ) :=
  ((integrableOn_signedDual_determinant_vandermonde a t ht x).mono_set
    (fun _ hy => hy.1)).const_mul _

end LaguerrePolyaEvolutions
