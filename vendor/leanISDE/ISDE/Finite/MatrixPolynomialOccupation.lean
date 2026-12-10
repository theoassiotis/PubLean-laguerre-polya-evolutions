import ISDE.Finite.MatrixSpectralNoncollision
import ISDE.Finite.ContinuousProcessMeasurability
import LaguerreEvolution.Internal.LaguerreTraceMomentLimit
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Occupation of matrix test zero sets for the Hermitian diffusion (74) in
arXiv:2408.00717v2. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ContDiff ENNReal NNReal Topology
open Matrix

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates (coordinatesOfMatrix matrixOfCoordinates_coordinatesOfMatrix)

/-- At an invertible Hermitian matrix, the actual real noise columns of (74)
span the real vector space of Hermitian matrices. -/
theorem exists_sum_smul_matrixNoiseLinear_eq {N : ℕ} (H A : Hermitian N)
    (hH : IsUnit (H : ComplexMatrix N)) :
    ∃ w : MatrixDriver N → ℝ,
      (∑ u, w u • matrixNoiseLinear (matrixDirection u) H) = A := by
  let C := (A : ComplexMatrix N) * (H : ComplexMatrix N)⁻¹
  refine ⟨coordinatesOfMatrix C, ?_⟩
  rw [sum_smul_matrixNoiseLinear]
  rw [show matrixFromDrivers (coordinatesOfMatrix C) = C from matrixOfCoordinates_coordinatesOfMatrix C]
  have hCH : C * (H : ComplexMatrix N) = A := by
    let := hH.invertible
    simp [C, Matrix.mul_assoc, Matrix.inv_mul_of_invertible]
  have hHC : (H : ComplexMatrix N) * Cᴴ = A := by
    calc
      _ = (C * (H : ComplexMatrix N))ᴴ := by
        rw [show (C * (H : ComplexMatrix N))ᴴ = (H : ComplexMatrix N)ᴴ * Cᴴ from
          conjTranspose_mul _ _, show (H : ComplexMatrix N)ᴴ = H from H.property.star_eq]
      _ = (A : ComplexMatrix N)ᴴ := congrArg Matrix.conjTranspose hCH
      _ = A := A.property.star_eq
  apply Subtype.ext
  rw [matrixNoiseLinear_coe, hCH, hHC, ← two_smul ℝ, smul_smul]
  norm_num

/-- The quadratic variation density of one real matrix observable is the
sum of the squares of its derivatives in the original real noise columns. -/
noncomputable def matrixCoordinateTestVariance {N : ℕ} (q : MatrixCoordinates N → ℝ)
    (z : MatrixCoordinates N) : ℝ :=
  ∑ u : MatrixDriverIndex N, matrixCoordinateTestNoise q z u ^ 2

/-- The zero diffusion of a real test at a positive definite matrix forces
its full real Fréchet derivative to vanish. -/
theorem matrixCoordinateTestVariance_eq_zero_iff {N : ℕ} (q : MatrixCoordinates N → ℝ)
    (z : MatrixCoordinates N) (hz : (((matrixCoordinates N).symm z : Hermitian N) :
      ComplexMatrix N).PosDef) :
    matrixCoordinateTestVariance q z = 0 ↔ fderiv ℝ q z = 0 := by
  constructor
  · intro h
    have hnoise (u : MatrixDriverIndex N) : matrixCoordinateTestNoise q z u = 0 := by
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
        (matrixCoordinateTestNoise q z i))).mp h u (Finset.mem_univ _)
      nlinarith
    ext v
    obtain ⟨w, hw⟩ := exists_sum_smul_matrixNoiseLinear_eq
      ((matrixCoordinates N).symm z) ((matrixCoordinates N).symm v) hz.isUnit
    have he : (∑ u : MatrixDriverIndex N, w (matrixDriver N u) •
        (fun i => noiseCoordinate z i u)) = v := by
      have hsum := Fintype.sum_equiv (matrixDriver N)
        (fun u => w (matrixDriver N u) • matrixNoiseLinear (matrixDirection (matrixDriver N u))
          ((matrixCoordinates N).symm z))
        (fun u => w u • matrixNoiseLinear (matrixDirection u) ((matrixCoordinates N).symm z))
        (fun _ => rfl)
      have hcoords := congrArg (matrixCoordinates N) (hsum.trans hw)
      simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply, noiseCoordinate] using hcoords
    change fderiv ℝ q z v = 0
    rw [← he, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [map_smul]
    change w (matrixDriver N u) • matrixCoordinateTestNoise q z u = 0
    simp [hnoise u]
  · intro h
    simp [matrixCoordinateTestVariance, matrixCoordinateTestNoise, h]

private theorem scalar_fderiv_apply (f : ℝ → ℝ) (x v : ℝ) :
    fderiv ℝ f x v = deriv f x * v := by
  rw [← fderiv_apply_one_eq_deriv]
  calc
    _ = fderiv ℝ f x (v • (1 : ℝ)) := by simp
    _ = _ := by simp [mul_comm]

private theorem scalar_second_fderiv_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x v w : ℝ) :
    fderiv ℝ (fderiv ℝ f) x v w = deriv (deriv f) x * (v * w) := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hEq := (h.clm_apply (hasFDerivAt_const (1 : ℝ) x)).fderiv
  change fderiv ℝ (deriv f) x = _ at hEq
  have hOne : deriv (deriv f) x = fderiv ℝ (fderiv ℝ f) x 1 1 := by
    rw [← fderiv_apply_one_eq_deriv, hEq]
    simp
  let L := fderiv ℝ (fderiv ℝ f) x
  change L v w = deriv (deriv f) x * (v * w)
  have he₁ : L v = v • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul v (1 : ℝ)
  have he₂ : L 1 w = w * L 1 1 := by
    simpa only [smul_eq_mul, mul_one] using (L 1).map_smul w (1 : ℝ)
  rw [he₁, _root_.smul_apply, he₂, show L 1 1 = deriv (deriv f) x from hOne.symm]
  simp only [smul_eq_mul]
  ring

private theorem matrixCoordinateTestGenerator_comp_scalar {N : ℕ} (η : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {q : MatrixCoordinates N → ℝ} (hq : ContDiff ℝ 2 q) (z : MatrixCoordinates N) :
    matrixCoordinateTestGenerator η (f ∘ q) z =
      deriv f (q z) * matrixCoordinateTestGenerator η q z +
        (1 / 2 : ℝ) * deriv (deriv f) (q z) * matrixCoordinateTestVariance q z := by
  have h₁ := ((hf.differentiable (by norm_num) (q z)).hasFDerivAt.comp z
    (hq.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have h₂ := secondFDeriv_comp hf.contDiffAt hq.contDiffAt (z := z)
  unfold matrixCoordinateTestGenerator matrixCoordinateTestVariance
  rw [h₁, ContinuousLinearMap.comp_apply, scalar_fderiv_apply]
  simp_rw [h₂, scalar_fderiv_apply, scalar_second_fderiv_apply hf, ← pow_two,
    Finset.sum_add_distrib, ← Finset.mul_sum, matrixCoordinateTestNoise]
  ring

private def matrixOccupationBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def matrixOccupationProfile (x : ℝ) : ℝ :=
  matrixOccupationBump x * (x ^ 2 / 2)

private theorem contDiff_matrixOccupationProfile : ContDiff ℝ 2 matrixOccupationProfile :=
  matrixOccupationBump.contDiff.mul ((contDiff_id.pow 2).div_const _)

private theorem hasCompactSupport_matrixOccupationProfile : HasCompactSupport matrixOccupationProfile :=
  matrixOccupationBump.hasCompactSupport.mul_right

private theorem matrixOccupationProfile_eq_quadratic :
    matrixOccupationProfile =ᶠ[𝓝 (0 : ℝ)] fun x => x ^ 2 / 2 := by
  filter_upwards [matrixOccupationBump.eventuallyEq_one] with x hx
  change matrixOccupationBump x = 1 at hx
  simp [matrixOccupationProfile, hx]

private theorem matrixOccupationProfile_zero : matrixOccupationProfile 0 = 0 := by
  simp [matrixOccupationProfile]

private theorem matrixOccupationProfile_second_zero :
    deriv (deriv matrixOccupationProfile) 0 = 1 := by
  rw [matrixOccupationProfile_eq_quadratic.deriv.deriv_eq]
  have he : deriv (fun x : ℝ => x ^ 2 / 2) = id := by
    funext x
    simp [deriv_div_const]
  rw [he]
  exact deriv_id (x := (0 : ℝ))

private theorem matrixOccupationProfile_first_zero :
    deriv matrixOccupationProfile 0 = 0 := by
  rw [matrixOccupationProfile_eq_quadratic.deriv_eq]
  simp

private theorem notMem_tsupport_matrixOccupationProfile {x : ℝ} (hx : 2 < |x|) :
    x ∉ tsupport matrixOccupationProfile := by
  intro h
  have he : x ∈ tsupport (matrixOccupationBump : ℝ → ℝ) := tsupport_mul_subset_left h
  rw [matrixOccupationBump.tsupport_eq] at he
  exact hx.not_ge (by simpa [Metric.mem_closedBall, Real.dist_eq, matrixOccupationBump] using he)

private noncomputable def matrixOccupationScale (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem matrixOccupationScale_pos (n : ℕ) : 0 < matrixOccupationScale n := by
  unfold matrixOccupationScale
  positivity

private noncomputable def matrixOccupationTest (n : ℕ) (x : ℝ) : ℝ :=
  (matrixOccupationScale n)⁻¹ ^ 2 * matrixOccupationProfile (matrixOccupationScale n * x)

private theorem contDiff_matrixOccupationTest (n : ℕ) : ContDiff ℝ 2 (matrixOccupationTest n) :=
  contDiff_const.mul (contDiff_matrixOccupationProfile.comp (contDiff_const.mul contDiff_id))

private theorem deriv_matrixOccupationTest (n : ℕ) (x : ℝ) :
    deriv (matrixOccupationTest n) x =
      (matrixOccupationScale n)⁻¹ * deriv matrixOccupationProfile (matrixOccupationScale n * x) := by
  set a := matrixOccupationScale n
  have ha : a ≠ 0 := (matrixOccupationScale_pos n).ne'
  have hlin (y : ℝ) : HasDerivAt (fun t => a * t) a y := by
    simpa using (hasDerivAt_id' y).const_mul a
  have hd := ((contDiff_matrixOccupationProfile.differentiable (by norm_num) (a * x)).hasDerivAt.comp
    x (hlin x)).const_mul (a⁻¹ ^ 2)
  change deriv (fun y => a⁻¹ ^ 2 * (matrixOccupationProfile ∘ fun t => a * t) y) x = _
  rw [hd.deriv]
  field_simp

private theorem deriv_deriv_matrixOccupationTest (n : ℕ) (x : ℝ) :
    deriv (deriv (matrixOccupationTest n)) x =
      deriv (deriv matrixOccupationProfile) (matrixOccupationScale n * x) := by
  rw [show deriv (matrixOccupationTest n) = fun y =>
    (matrixOccupationScale n)⁻¹ * deriv matrixOccupationProfile (matrixOccupationScale n * y)
      from funext (deriv_matrixOccupationTest n)]
  set a := matrixOccupationScale n
  have ha : a ≠ 0 := (matrixOccupationScale_pos n).ne'
  have hlin (y : ℝ) : HasDerivAt (fun t => a * t) a y := by
    simpa using (hasDerivAt_id' y).const_mul a
  have hs : ContDiff ℝ 1 (deriv matrixOccupationProfile) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) matrixOccupationProfile from
      contDiff_matrixOccupationProfile)).2.2
  have hdq := (hs.differentiable (by norm_num) (a * x)).hasDerivAt
  have hd := (hdq.comp x (hlin x)).const_mul a⁻¹
  change deriv (fun y => a⁻¹ * (deriv matrixOccupationProfile ∘ fun t => a * t) y) x = _
  rw [hd.deriv]
  field_simp

private theorem matrixOccupationTest_eventually (x : ℝ) :
    ∀ᶠ n in atTop, matrixOccupationTest n x = 0 ∧ deriv (matrixOccupationTest n) x = 0 ∧
      deriv (deriv (matrixOccupationTest n)) x = (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · simp [hx, matrixOccupationTest, matrixOccupationProfile_zero, deriv_matrixOccupationTest,
      matrixOccupationProfile_first_zero, deriv_deriv_matrixOccupationTest,
      matrixOccupationProfile_second_zero]
  · have ht : Tendsto matrixOccupationScale atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_gt_atTop (2 / |x|)] with n hn
    have hlarge : 2 < |matrixOccupationScale n * x| := by
      rw [abs_mul, abs_of_pos (matrixOccupationScale_pos n)]
      exact (div_lt_iff₀ (abs_pos.mpr hx)).mp hn
    have hθ := notMem_tsupport_matrixOccupationProfile hlarge
    have h₁ := deriv_of_notMem_tsupport hθ
    have h₂ := deriv_of_notMem_tsupport (fun he => hθ (tsupport_deriv_subset he))
    simp [matrixOccupationTest, deriv_matrixOccupationTest, deriv_deriv_matrixOccupationTest,
      image_eq_zero_of_notMem_tsupport hθ, h₁, h₂, hx]

private theorem matrixOccupationScalars_bound :
    ∃ A B C : ℝ, ∀ n x, ‖matrixOccupationTest n x‖ ≤ A ∧
      ‖deriv (matrixOccupationTest n) x‖ ≤ B ∧
      ‖deriv (deriv (matrixOccupationTest n)) x‖ ≤ C := by
  have h₁ : ContDiff ℝ 1 (deriv matrixOccupationProfile) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) matrixOccupationProfile from
      contDiff_matrixOccupationProfile)).2.2
  obtain ⟨A, hA⟩ := hasCompactSupport_matrixOccupationProfile.exists_bound_of_continuous
    contDiff_matrixOccupationProfile.continuous
  obtain ⟨B, hB⟩ := hasCompactSupport_matrixOccupationProfile.deriv.exists_bound_of_continuous h₁.continuous
  obtain ⟨C, hC⟩ := hasCompactSupport_matrixOccupationProfile.deriv.deriv.exists_bound_of_continuous
    h₁.continuous_deriv_one
  refine ⟨A, B, C, fun n x => ?_⟩
  have hs : 1 ≤ matrixOccupationScale n := by unfold matrixOccupationScale; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hi : ‖(matrixOccupationScale n)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (matrixOccupationScale_pos n))]
    exact inv_le_one_of_one_le₀ hs
  have hi2 : ‖(matrixOccupationScale n)⁻¹‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [matrixOccupationTest, deriv_matrixOccupationTest, deriv_deriv_matrixOccupationTest, norm_mul,
    norm_pow, norm_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hi2).trans (hA _),
    (mul_le_of_le_one_left (norm_nonneg _) hi).trans (hB _), hC _⟩

private theorem continuous_matrixCoordinateTestVariance {N : ℕ} {q : MatrixCoordinates N → ℝ}
    (hq : ContDiff ℝ 2 q) : Continuous (matrixCoordinateTestVariance q) := by
  apply continuous_finsetSum
  intro u hu
  exact (continuous_matrixCoordinateTestNoise q hq u).pow 2

private theorem matrixCoordinateTestVariance_nonneg {N : ℕ} (q : MatrixCoordinates N → ℝ)
    (z : MatrixCoordinates N) : 0 ≤ matrixCoordinateTestVariance q z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem hasCompactSupport_matrixCoordinateTestVariance {N : ℕ}
    {q : MatrixCoordinates N → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (matrixCoordinateTestVariance q) := by
  apply hq.mono'
  intro z hz
  by_contra h
  exact hz (by simp [matrixCoordinateTestVariance, matrixCoordinateTestNoise, fderiv_of_notMem_tsupport ℝ h])

private theorem hasCompactSupport_matrixCoordinateTestGenerator {N : ℕ}
    (η : ℝ) {q : MatrixCoordinates N → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (matrixCoordinateTestGenerator η q) := by
  apply hq.mono'
  intro z hz
  by_contra h
  have h₂ : z ∉ tsupport (fderiv ℝ q) := fun he => h (tsupport_fderiv_subset ℝ he)
  exact hz (by simp [matrixCoordinateTestGenerator, fderiv_of_notMem_tsupport ℝ h,
    fderiv_of_notMem_tsupport ℝ h₂])

section Occupation

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
variable {η : ℝ} {H₀ : Hermitian N}

private noncomputable def matrixHorizonMeasure (T : ℝ≥0) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))

private noncomputable instance (T : ℝ≥0) : IsFiniteMeasure (matrixHorizonMeasure T) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := (T : ℝ)))).trans_lt
    (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne

private theorem aestronglyMeasurable_matrixHorizonObservable (X : MatrixSDESolution D η H₀)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : MatrixCoordinates N → E} (hf : Continuous f) (T : ℝ≥0) :
    AEStronglyMeasurable (fun p : ℝ × Ω => f (X.X p.1.toNNReal p.2)) ((matrixHorizonMeasure T).prod P) :=
  (aestronglyMeasurable_uncurry_realTime_of_aeContinuous (fun r w => f (X.X r w))
    (fun r => hf.measurable.comp ((X.adapted r).mono (D.filtration.le r)).measurable)
    (X.continuous.mono fun _ hc => hf.comp hc)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)

private theorem integrable_matrixHorizonObservable (X : MatrixSDESolution D η H₀)
    {f : MatrixCoordinates N → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) (T : ℝ≥0) :
    Integrable (fun p : ℝ × Ω => f (X.X p.1.toNNReal p.2)) ((matrixHorizonMeasure T).prod P) := by
  obtain ⟨M, hM⟩ := hfs.exists_bound_of_continuous hf
  exact (integrable_const M).mono' (aestronglyMeasurable_matrixHorizonObservable X hf T)
    (Eventually.of_forall fun _ => hM _)

private theorem integral_matrixCoordinateTestGenerator (X : MatrixSDESolution D η H₀)
    {f : MatrixCoordinates N → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) (T : ℝ≥0) :
    (∫ p : ℝ × Ω, matrixCoordinateTestGenerator η f (X.X p.1.toNNReal p.2)
      ∂(matrixHorizonMeasure T).prod P) =
        ∫ w, (f (X.X T w) - f (X.X 0 w)) ∂P := by
  have hG := integrable_matrixHorizonObservable X (continuous_matrixCoordinateTestGenerator η f hf)
    (hasCompactSupport_matrixCoordinateTestGenerator η hfs) T
  let J (u : MatrixDriverIndex N) (w : Ω) : ℝ := matrixObservableNoiseIntegral X f hf u T w
  have hJ (u : MatrixDriverIndex N) : Integrable (J u) P ∧ (∫ w, J u w ∂P) = 0 := by
    let g : ℝ≥0 → Ω → ℝ := fun _ _ => 1
    have hcap : boundedClosedExitTime g T = fun _ => T := by
      funext w
      exact boundedClosedExitTime_eq_cap_of_positive g T w continuous_const (fun _ _ => one_pos)
    have h := matrixObservableNoiseIntegral_closedExit X f hf hfs g
      (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) T u
    dsimp only at h
    rw [hcap] at h
    exact h
  have hS : Integrable (fun w => ∑ u, J u w) P :=
    integrable_finsetSum _ fun u _ => (hJ u).1
  have he := integral_congr_ae (X.ito_C2_fixedTime f hf T)
  change (∫ w, (f (X.X T w) - f (X.X 0 w)) ∂P) =
    ∫ w, (∑ u, J u w) + ∫ r, matrixCoordinateTestGenerator η f (X.X r.toNNReal w)
      ∂matrixHorizonMeasure T ∂P at he
  have hR : Integrable (fun w => ∫ r, matrixCoordinateTestGenerator η f (X.X r.toNNReal w)
      ∂matrixHorizonMeasure T) P := hG.swap.integral_prod_left
  rw [integral_add hS hR,
    integral_finsetSum _ (fun u _ => (hJ u).1),
    Finset.sum_eq_zero (fun u _ => (hJ u).2), zero_add,
    ← integral_prod_symm _ hG] at he
  exact he.symm

set_option maxHeartbeats 1600000 in
private theorem MatrixSDESolution.ae_matrixTestVariance_zero_of_compactSupport
    (X : MatrixSDESolution D η H₀) {q : MatrixCoordinates N → ℝ}
    (hq : ContDiff ℝ 2 q) (hqK : HasCompactSupport q) (T : ℝ≥0) :
    ∀ᵐ p : ℝ × Ω ∂(matrixHorizonMeasure T).prod P,
      q (X.X p.1.toNNReal p.2) = 0 →
        matrixCoordinateTestVariance q (X.X p.1.toNNReal p.2) = 0 := by
  let ν := matrixHorizonMeasure T
  let Z (p : ℝ × Ω) := X.X p.1.toNNReal p.2
  let V := matrixCoordinateTestVariance q
  let f (n : ℕ) := matrixOccupationTest n ∘ q
  let G (n : ℕ) (p : ℝ × Ω) := matrixCoordinateTestGenerator η (f n) (Z p)
  let L (p : ℝ × Ω) := if q (Z p) = 0 then (1 / 2 : ℝ) * V (Z p) else 0
  let F (n : ℕ) (w : Ω) := f n (X.X T w) - f n (X.X 0 w)
  have hf (n : ℕ) : ContDiff ℝ 2 (f n) := (contDiff_matrixOccupationTest n).comp hq
  have hfK (n : ℕ) : HasCompactSupport (f n) := by
    apply hqK.mono'
    intro z hz
    by_contra h
    have hqz := image_eq_zero_of_notMem_tsupport h
    exact hz (by simp [f, matrixOccupationTest, hqz, matrixOccupationProfile_zero])
  obtain ⟨A, B, C, hABC⟩ := matrixOccupationScalars_bound
  obtain ⟨Bq, hBq⟩ := (hasCompactSupport_matrixCoordinateTestGenerator η hqK).exists_bound_of_continuous
    (continuous_matrixCoordinateTestGenerator η q hq)
  obtain ⟨Cq, hCq⟩ := (hasCompactSupport_matrixCoordinateTestVariance hqK).exists_bound_of_continuous
    (continuous_matrixCoordinateTestVariance hq)
  have hF_m (n : ℕ) : AEStronglyMeasurable (F n) P := by
    apply AEStronglyMeasurable.sub <;> rename_i t <;>
      exact (hf n).continuous.measurable.comp
        (((X.adapted _).mono (D.filtration.le _)).measurable) |>.aestronglyMeasurable
  have hF_b (n : ℕ) (w : Ω) : ‖F n w‖ ≤ A + A :=
    (norm_sub_le _ _).trans (add_le_add (hABC _ _).1 (hABC _ _).1)
  have hF_l (w : Ω) : Tendsto (fun n => F n w) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [matrixOccupationTest_eventually (q (X.X T w)),
      matrixOccupationTest_eventually (q (X.X 0 w))] with n hT h0
    simp [F, f, hT.1, h0.1]
  have hF_t : Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ)) (fun _ => A + A)
        (Eventually.of_forall hF_m) (Eventually.of_forall fun n => Eventually.of_forall (hF_b n))
        (integrable_const _) (Eventually.of_forall hF_l))
  have hG_m (n : ℕ) : AEStronglyMeasurable (G n) (ν.prod P) :=
    aestronglyMeasurable_matrixHorizonObservable X (continuous_matrixCoordinateTestGenerator η (f n) (hf n)) T
  have hG_b (n : ℕ) (p : ℝ × Ω) : ‖G n p‖ ≤ B * Bq + (1 / 2 : ℝ) * C * Cq := by
    change ‖matrixCoordinateTestGenerator η (f n) (Z p)‖ ≤ _
    rw [matrixCoordinateTestGenerator_comp_scalar η (contDiff_matrixOccupationTest n) hq]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact add_le_add (mul_le_mul ((hABC _ _).2.1) (hBq _) (norm_nonneg _)
      ((norm_nonneg _).trans (hABC n (q (Z p))).2.1))
      (mul_le_mul (mul_le_mul_of_nonneg_left ((hABC _ _).2.2) (by norm_num)) (hCq _)
        (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hABC n (q (Z p))).2.2)))
  have hG_l (p : ℝ × Ω) : Tendsto (fun n => G n p) atTop (𝓝 (L p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [matrixOccupationTest_eventually (q (Z p))] with n hn
    change L p = matrixCoordinateTestGenerator η (f n) (Z p)
    rw [matrixCoordinateTestGenerator_comp_scalar η (contDiff_matrixOccupationTest n) hq, hn.2.1, hn.2.2]
    by_cases hp : q (Z p) = 0 <;> simp [L, V, hp]
  have hG_t : Tendsto (fun n => ∫ p, G n p ∂ν.prod P) atTop (𝓝 (∫ p, L p ∂ν.prod P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B * Bq + (1 / 2 : ℝ) * C * Cq)
      (Eventually.of_forall hG_m) (Eventually.of_forall fun n => Eventually.of_forall (hG_b n))
      (integrable_const _) (Eventually.of_forall hG_l)
  have hFt' : Tendsto (fun n => ∫ p, G n p ∂ν.prod P) atTop (𝓝 0) :=
    hF_t.congr' (Eventually.of_forall fun n => (integral_matrixCoordinateTestGenerator X (hf n) (hfK n) T).symm)
  have hL_zero : (∫ p, L p ∂ν.prod P) = 0 := tendsto_nhds_unique hG_t hFt'
  have hL_m : AEStronglyMeasurable L (ν.prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop hG_m (Eventually.of_forall hG_l)
  have hL_b (p : ℝ × Ω) : ‖L p‖ ≤ (1 / 2 : ℝ) * Cq := by
    by_cases hp : q (Z p) = 0
    · simp only [L, ite_eq_left hp, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hCq _) (by norm_num)
    · simp only [L, ite_eq_right hp, norm_zero]
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (hCq (Z p)))
  have hL_i : Integrable L (ν.prod P) :=
    (integrable_const _).mono' hL_m (Eventually.of_forall hL_b)
  have hL_nonneg : 0 ≤ᵐ[ν.prod P] L := Eventually.of_forall fun p => by
    change 0 ≤ L p
    by_cases hp : q (Z p) = 0
    · simp only [L, ite_eq_left hp]
      exact mul_nonneg (by norm_num) (matrixCoordinateTestVariance_nonneg q _)
    · simp [L, hp]
  have hL_ae : ∀ᵐ p ∂ν.prod P, L p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hL_nonneg hL_i).mp hL_zero
  refine hL_ae.mono fun p hp hzero => ?_
  change q (Z p) = 0 at hzero
  simp only [L, ite_eq_left hzero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (by norm_num)

/-- On the zero set of a C² real observable of (74), its squared diffusion
coefficient vanishes for almost every pair (time, path) on every bounded horizon. -/
theorem MatrixSDESolution.ae_matrixCoordinateTestVariance_zero
    (X : MatrixSDESolution D η H₀) {q : MatrixCoordinates N → ℝ}
    (hq : ContDiff ℝ 2 q) (T : ℝ≥0) :
    ∀ᵐ p : ℝ × Ω ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).prod P,
      q (X.X p.1.toNNReal p.2) = 0 →
        matrixCoordinateTestVariance q (X.X p.1.toNNReal p.2) = 0 := by
  let b (k : ℕ) : ContDiffBump (0 : MatrixCoordinates N) :=
    ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
  let f (k : ℕ) (z : MatrixCoordinates N) := b k z * q z
  have hs (k : ℕ) : ContDiff ℝ 2 (f k) := (b k).contDiff.mul hq
  have hK (k : ℕ) : HasCompactSupport (f k) := (b k).hasCompactSupport.mul_right
  have hm := ae_all_iff.mpr fun k => X.ae_matrixTestVariance_zero_of_compactSupport (hs k) (hK k) T
  refine hm.mono fun p hp hzero => ?_
  let z := X.X p.1.toNNReal p.2
  obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
  have hball : z ∈ Metric.ball (0 : MatrixCoordinates N) (b k).rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖z‖ < (k : ℝ) + 1
    linarith
  have hf : f k =ᶠ[𝓝 z] q := by
    filter_upwards [(b k).eventuallyEq_one_of_mem_ball hball] with v hv
    change b k v = 1 at hv
    simp [f, hv]
  have hfk : f k z = 0 := hf.eq_of_nhds.trans hzero
  have he := hp k hfk
  change matrixCoordinateTestVariance (f k) z = 0 at he
  change matrixCoordinateTestVariance q z = 0
  simpa only [matrixCoordinateTestVariance, matrixCoordinateTestNoise, hf.fderiv_eq] using he

/-- On a zero set of a smooth real test of (74), the full real derivative
vanishes at almost every positive-definite time and sample. -/
theorem MatrixSDESolution.ae_matrixCoordinateTest_fderiv_zero
    (X : MatrixSDESolution D η H₀) {q : MatrixCoordinates N → ℝ}
    (hq : ContDiff ℝ 2 q) (T : ℝ≥0) :
    ∀ᵐ p : ℝ × Ω ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).prod P,
      q (X.X p.1.toNNReal p.2) = 0 →
        (X.matrix p.1.toNNReal p.2 : ComplexMatrix N).PosDef →
          fderiv ℝ q (X.X p.1.toNNReal p.2) = 0 :=
  (X.ae_matrixCoordinateTestVariance_zero hq T).mono fun _ hw hq0 hpos =>
    (matrixCoordinateTestVariance_eq_zero_iff _ _ hpos).mp (hw hq0)

end Occupation

end ISDE.Finite
