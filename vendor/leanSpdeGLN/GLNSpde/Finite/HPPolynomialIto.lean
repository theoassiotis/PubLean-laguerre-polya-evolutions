module

public import GLNSpde.Finite.HPPolynomial
public import GLNSpde.Finite.PolynomialDerivatives
public import GLNSpde.Finite.PolynomialPath
public import GLNSpde.Stochastic.ComplexCompensator
import MatrixBougerol.GeneralContinuousVectorIto
import MatrixBougerol.ContinuousMatrixItoProduct
import MatrixBougerol.DeterministicExponentialIto

/-! The finite Cauchy polynomial Itô equation from the actual real Brownian
drivers. Rank division is transported through the spectral parameter. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums

namespace GLNSpde

open Draft

variable {n : ℕ}

/-- The row and spectral ways of applying the source rank division agree. -/
theorem hp_reversePolynomial_scaled (x : Fin n → ℝ) (z : ℂ) :
    reversePolynomial x (z / n) = reversePolynomial (scaledRow x) z := by
  unfold reversePolynomial
  apply Finset.prod_congr rfl
  intro i _
  unfold scaledRow
  push_cast
  ring

private theorem hp_omitOne_scaled (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    omitOne x i (z / n) = omitOne (scaledRow x) i z := by
  unfold omitOne
  apply Finset.prod_congr rfl
  intro j _
  unfold scaledRow
  push_cast
  ring

/-- The particle derivative carries exactly one inverse-rank factor. -/
theorem hp_particleDerivative_scaled (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    particleDerivative x i (z / n) = (n : ℂ)⁻¹ * particleDerivative (scaledRow x) i z := by
  unfold particleDerivative
  rw [hp_omitOne_scaled]
  ring

/-- Use the original particles and the argument `z/N` in the Itô formula. -/
theorem hp_polynomial_drift_raw (s : ℂ) (hn : n ≠ 0)
    (x : Fin n → ℝ) (hx : Function.Injective x) (z : ℂ) :
    (∑ i, particleDerivative x i (z / n) * (hpFiniteDrift s x i : ℂ)) =
      finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z := by
  rw [← hp_scaled_polynomial_drift s n hn x hx z]
  apply Finset.sum_congr rfl
  intro i _
  rw [hp_particleDerivative_scaled]
  push_cast
  ring

/-- The raw-coordinate real Brownian coefficient in the finite Cauchy polynomial. -/
noncomputable def hpPolynomialCoefficient (x : Fin n → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  particleDerivative x i (z / n) * (hpFiniteDiffusion x i : ℂ)

theorem hp_polynomial_covariation_raw (x : Fin n → ℝ) (z w : ℂ) :
    (∑ i, hpPolynomialCoefficient x i z * hpPolynomialCoefficient x i w) =
      2 * covariationDensity (reversePolynomial (scaledRow x)) z w +
        finiteHPBracketError (scaledRow x) z w := by
  rw [← hp_scaled_polynomial_covariation]
  apply Finset.sum_congr rfl
  intro i _
  unfold hpPolynomialCoefficient
  rw [hp_particleDerivative_scaled, hp_particleDerivative_scaled]
  push_cast
  ring

/-- The finite Cauchy diffusion is continuous even at zero and collision rows. -/
theorem continuous_hpFiniteDiffusion :
    Continuous (fun x : Fin n → ℝ => fun i => hpFiniteDiffusion x i) := by
  apply continuous_pi
  intro i
  unfold hpFiniteDiffusion
  exact Real.continuous_sqrt.comp (continuous_const.mul ((continuous_apply i).pow 2 |>.add continuous_const))

theorem continuous_hpPolynomialCoefficient (z : ℂ) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => hpPolynomialCoefficient x i z) :=
  ((continuous_particleDerivative i).comp (continuous_id.prodMk continuous_const)).mul
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_hpFiniteDiffusion))

theorem continuous_hpPolynomial_drift (s : ℂ) (z : ℂ) :
    Continuous (fun x : Fin n → ℝ => finiteHPDriftProposed n s (reversePolynomial (scaledRow x)) z) := by
  have hscale : Continuous (scaledRow : (Fin n → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i => (continuous_apply i).div_const _
  have hp : Continuous (fun x : Fin n → ℝ => reversePolynomial x z) :=
    continuous_reversePolynomial.comp (continuous_id.prodMk continuous_const)
  have hd : Continuous (fun x : Fin n → ℝ => deriv (reversePolynomial x) z) := by
    simp_rw [(hasDerivAt_reversePolynomial _ z).deriv]
    apply continuous_finsetSum
    intro i _
    have hc : Continuous (fun x : Fin n → ℝ => (x i : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_apply i)
    have ho : Continuous (fun x : Fin n → ℝ => omitOne x i z) := by
      unfold omitOne
      exact continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply j)))
    exact hc.neg.mul ho
  have hdd : Continuous (fun x : Fin n → ℝ => deriv₂ (reversePolynomial x) z) := by
    simp_rw [deriv₂_reversePolynomial]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    have ho : Continuous (fun x : Fin n → ℝ => omitTwo x i j z) := by
      unfold omitTwo
      exact continuous_finsetProd _ fun k _ => continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k)))
    exact ((Complex.continuous_ofReal.comp (continuous_apply i)).mul
      (Complex.continuous_ofReal.comp (continuous_apply j))).mul ho
  have h : Continuous (fun x : Fin n → ℝ => finiteHPDriftProposed n s (reversePolynomial x) z) := by
    unfold finiteHPDriftProposed hpDrift
    fun_prop
  exact h.comp hscale

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ}

theorem hp_noise_adapted {X : Process Ω (Fin n → ℝ)} (hXa : StronglyAdapted F X) :
    StronglyAdapted F (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) := fun t =>
  continuous_hpFiniteDiffusion.comp_stronglyMeasurable (hXa t)

theorem hp_noise_continuous {X : Process Ω (Fin n → ℝ)}
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => fun i => hpFiniteDiffusion (X t ω) i) :=
  hXc.mono fun _ hc => continuous_hpFiniteDiffusion.comp hc

/-- An arbitrary real projection covers both real coordinates of the complex equation. -/
noncomputable def hpPolynomialNoise (X : Process Ω (Fin n → ℝ))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) (t : Time) (ω : Ω) : ℝ :=
  L (hpPolynomialCoefficient (X t ω) j z)

theorem hpPolynomialNoise_adapted {X : Process Ω (Fin n → ℝ)} (hXa : StronglyAdapted F X)
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) : StronglyAdapted F (hpPolynomialNoise X L z j) := fun t =>
  (L.continuous.comp (continuous_hpPolynomialCoefficient z j)).comp_stronglyMeasurable (hXa t)

theorem hpPolynomialNoise_continuous {X : Process Ω (Fin n → ℝ)}
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => hpPolynomialNoise X L z j t ω) :=
  hXc.mono fun _ hc => (L.continuous.comp (continuous_hpPolynomialCoefficient z j)).comp hc

private theorem hp_diagonal_hessian_zero (X : Process Ω (Fin n → ℝ))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (i j : Fin n) (t : Time) (ω : Ω) :
    vectorSecondPartial (fun x => L (reversePolynomial x (z / n))) i j (X t ω) *
      (∑ k, diagonalDiffusion (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) i k t ω *
        diagonalDiffusion (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) j k t ω) = 0 := by
  by_cases hij : i = j
  · subst j
    rw [vectorSecondPartial_reversePolynomial_self, zero_mul]
  · suffices (∑ k, diagonalDiffusion (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) i k t ω *
        diagonalDiffusion (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) j k t ω) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [diagonalDiffusion, hij]
    · simp [diagonalDiffusion, hk]

variable [IsProbabilityMeasure P]

private theorem hp_partialIto_sum (X : Process Ω (Fin n → ℝ)) (hB : isBrownianFamily P F B)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time) :
    let V := fun t ω => fun i => hpFiniteDiffusion (X t ω) i
    let f := fun x : Fin n → ℝ => L (reversePolynomial x (z / n))
    let hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row (z / n))
    (fun ω => ∑ i, ∑ j, partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
      (isBrownianFamily_increment_indep hB j) X hXa hXc (diagonalDiffusion V i j)
      (diagonalDiffusion_adapted (hp_noise_adapted hXa) i j)
      (diagonalDiffusion_continuous (hp_noise_continuous hXc) i j) f hf i T ω) =ᵐ[P]
    (fun ω => ∑ j, driverIto hB j (hpPolynomialNoise X L z j)
      (hpPolynomialNoise_adapted hXa L z j) (hpPolynomialNoise_continuous hXc L z j) T ω) := by
  dsimp only
  let V := fun t ω => fun i => hpFiniteDiffusion (X t ω) i
  let f := fun x : Fin n → ℝ => L (reversePolynomial x (z / n))
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row (z / n))
  let I (i j : Fin n) := partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
    (isBrownianFamily_increment_indep hB j) X hXa hXc (diagonalDiffusion V i j)
    (diagonalDiffusion_adapted (hp_noise_adapted hXa) i j)
    (diagonalDiffusion_continuous (hp_noise_continuous hXc) i j) f hf i
  let J (j : Fin n) := driverIto hB j (hpPolynomialNoise X L z j)
    (hpPolynomialNoise_adapted hXa L z j) (hpPolynomialNoise_continuous hXc L z j)
  have hdiag (i : Fin n) : I i i = J i := by
    unfold I J partialIto weightedLocalIto driverIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    change vectorPartial f i (X t ω) * diagonalDiffusion V i i t ω = hpPolynomialNoise X L z i t ω
    simp only [f, vectorPartial_reversePolynomial, hpPolynomialNoise, hpPolynomialCoefficient]
    have he : diagonalDiffusion V i i t ω = hpFiniteDiffusion (X t ω) i := by simp [diagonalDiffusion, V]
    rw [he, mul_comm (L _)]
    exact (L.map_smul (hpFiniteDiffusion (X t ω) i) (particleDerivative (X t ω) i (z / n))).symm.trans
      (congrArg L (by rw [Complex.real_smul, mul_comm]))
  have hzero (i j : Fin n) : ∀ᵐ ω ∂P, j ≠ i → I i j T ω = 0 := by
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => (h hji).elim
    have hI : ∀ᵐ ω ∂P, ∀ t, I i j t ω = 0 := by
      unfold I partialIto weightedLocalIto
      apply MatrixBougerol.DeterministicExponentialIto.continuousLocalIto_of_zero
      intro t ω
      simp [diagonalDiffusion, hji]
    exact hI.mono fun _ h _ => h T
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hzero i)] with ω hω
  change (∑ i, ∑ j, I i j T ω) = ∑ j, J j T ω
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, hdiag i]
  · exact fun j _ hj => hω i j hj
  · simp

private theorem hp_drift_integral_projection (s : ℂ) (hn : n ≠ 0) (x : Time → Fin n → ℝ)
    (hxc : Continuous x) (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (ha : ∀ i, IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (x r.toNNReal) i) volume 0 (T : ℝ))
    (hs : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), Function.Injective (x r.toNNReal)) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (fun y => L (reversePolynomial y (z / n))) i (x r.toNNReal) *
        hpFiniteDrift s (x r.toNNReal) i) =
      L (∫ r in Ioc (0 : ℝ) (T : ℝ),
        finiteHPDriftProposed n s (reversePolynomial (scaledRow (x r.toNNReal))) z) := by
  have hv := hxc.comp continuous_real_toNNReal
  have hd : Continuous (fun r : ℝ =>
      finiteHPDriftProposed n s (reversePolynomial (scaledRow (x r.toNNReal))) z) :=
    (continuous_hpPolynomial_drift (n := n) s z).comp hv
  rw [← L.integral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hd.intervalIntegrable 0 T))]
  have hi (i : Fin n) : IntegrableOn (fun r : ℝ =>
      vectorPartial (fun y => L (reversePolynomial y (z / n))) i (x r.toNNReal) *
        hpFiniteDrift s (x r.toNNReal) i) (Ioc (0 : ℝ) (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    have hpart : Continuous (fun r : ℝ =>
        vectorPartial (fun y => L (reversePolynomial y (z / n))) i (x r.toNNReal)) := by
      simp_rw [vectorPartial_reversePolynomial]
      exact L.continuous.comp ((continuous_particleDerivative i).comp (hv.prodMk continuous_const))
    exact (ha i).continuousOn_mul hpart.continuousOn
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [hs] with r hr
  rw [← hp_polynomial_drift_raw s hn (x r.toNNReal) hr z, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vectorPartial_reversePolynomial, mul_comm (L _)]
  exact (L.map_smul (hpFiniteDrift s (x r.toNNReal) i) (particleDerivative (x r.toNNReal) i (z / n))).symm.trans
    (congrArg L (by rw [Complex.real_smul, mul_comm]))

/-- The corrected finite equation (61) on the original Cauchy Brownian
realization. Separation is required only for almost every time on the
integration window. In particular an initially tied row is permitted. -/
theorem finiteHPPolynomial_ito_fixedTime (s : ℂ) (hn : n ≠ 0)
    (X : Process Ω (Fin n → ℝ)) (hB : isBrownianFamily P F B)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ a b : ℝ,
      IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (X r.toNNReal ω) i) volume a b)
    (hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), hpFiniteDrift s (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j
        (diagonalDiffusion (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) i j)
        (diagonalDiffusion_adapted (hp_noise_adapted hXa) i j)
        (diagonalDiffusion_continuous (hp_noise_continuous hXc) i j) T ω))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      Function.Injective (X r.toNNReal ω)) :
    (fun ω => L (reversePolynomial (scaledRow (X T ω)) z - reversePolynomial (scaledRow (X 0 ω)) z -
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        finiteHPDriftProposed n s (reversePolynomial (scaledRow (X r.toNNReal ω))) z)) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (hpPolynomialNoise X L z j)
        (hpPolynomialNoise_adapted hXa L z j) (hpPolynomialNoise_continuous hXc L z j) T ω) := by
  let f := fun x : Fin n → ℝ => L (reversePolynomial x (z / n))
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row (z / n))
  let V := fun t ω => fun i => hpFiniteDiffusion (X t ω) i
  have h := continuous_vector_ito_C2_fixedTime (fun j t ω => B j ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun _ _ h a b _ => isBrownianFamily_cross_increment_indep hB h a b)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    X (fun t ω => hpFiniteDrift s (X t ω)) (diagonalDiffusion V) hXa hXc ha
    (diagonalDiffusion_adapted (hp_noise_adapted hXa))
    (diagonalDiffusion_continuous (hp_noise_continuous hXc)) hXI f hf T
  have hnoise := hp_partialIto_sum X hB hXa hXc L z T
  filter_upwards [h, hnoise, hXc, ae_all_iff.mpr ha, hs] with ω hω hN hC hA hS
  have hdrift := hp_drift_integral_projection s hn (fun t => X t ω) hC L z T
    (fun i => hA i 0 (T : ℝ)) hS
  dsimp only [f, V] at hω hN
  simp only [hp_diagonal_hessian_zero X L z, integral_zero, Finset.sum_const_zero,
    mul_zero, add_zero] at hω
  rw [hN, hdrift] at hω
  simp_rw [hp_reversePolynomial_scaled] at hω
  change L (_ - _ - _) = _
  simp only [map_sub]
  linarith only [hω]

/-- The actual dyadic weak Cauchy equation yields the canonical diagonal
integrals used by the finite-vector Itô formula, on the same Brownian basis. -/
theorem hpSDE_canonical_residual (s : ℂ) (X : Process Ω (Fin n → ℝ))
    (hB : isBrownianFamily P F B) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hSDE : ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => hpFiniteDiffusion (X t ω) i) (fun t ω => B i ω t) T k) atTop
      (fun ω => X T ω i - X 0 ω i - timeIntegral (fun t => hpFiniteDrift s (X t ω) i) T))
    (i : Fin n) (T : Time) :
    (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), hpFiniteDrift s (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j
        (diagonalDiffusion (fun t ω => fun i => hpFiniteDiffusion (X t ω) i) i j)
        (diagonalDiffusion_adapted (hp_noise_adapted hXa) i j)
        (diagonalDiffusion_continuous (hp_noise_continuous hXc) i j) T ω) := by
  let V := fun t ω => fun i => hpFiniteDiffusion (X t ω) i
  have hVa := hp_noise_adapted hXa
  have hVc := hp_noise_continuous hXc
  have hI := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun t ω => hpFiniteDiffusion (X t ω) i)
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hVa t))
    (hVc.mono fun _ hc => (continuous_apply i).comp hc) T (hSDE i T)
  simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg] at hI
  have hzero (j : Fin n) : ∀ᵐ ω ∂P, j ≠ i →
      driverIto hB j (diagonalDiffusion V i j) (diagonalDiffusion_adapted hVa i j)
        (diagonalDiffusion_continuous hVc i j) T ω = 0 := by
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => (h hji).elim
    have hz := MatrixBougerol.DeterministicExponentialIto.continuousLocalIto_of_zero
      (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
      (isBrownianFamily_increment_indep hB j) (diagonalDiffusion V i j)
      (diagonalDiffusion_adapted hVa i j) (diagonalDiffusion_continuous hVc i j)
      (by intro t ω; simp [diagonalDiffusion, hji])
    exact hz.mono fun _ h _ => h T
  refine hI.trans ?_
  filter_upwards [ae_all_iff.mpr hzero] with ω hω
  change continuousLocalIto _ F _ _ (fun t ω => hpFiniteDiffusion (X t ω) i) _ _ T ω =
    ∑ j, driverIto hB j (diagonalDiffusion V i j) (diagonalDiffusion_adapted hVa i j)
      (diagonalDiffusion_continuous hVc i j) T ω
  rw [Finset.sum_eq_single i]
  · have he : diagonalDiffusion V i i = fun t ω => hpFiniteDiffusion (X t ω) i := by
      funext t ω
      simp [diagonalDiffusion, V]
    simp only [driverIto, he]
  · exact fun j _ hj => hω j hj
  · simp

/-- The finite Cauchy polynomial equation follows from the original dyadic
weak equation. Every stochastic term uses the supplied original drivers. -/
theorem finiteHPPolynomial_ito_of_dyadic (s : ℂ) (hn : n ≠ 0)
    (X : Process Ω (Fin n → ℝ)) (hB : isBrownianFamily P F B)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hint : ∀ᵐ ω ∂P, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (X r.toNNReal ω) i) volume 0 (T : ℝ))
    (hSDE : ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => hpFiniteDiffusion (X t ω) i) (fun t ω => B i ω t) T k) atTop
      (fun ω => X T ω i - X 0 ω i - timeIntegral (fun t => hpFiniteDrift s (X t ω) i) T))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      Function.Injective (X r.toNNReal ω)) :
    (fun ω => L (reversePolynomial (scaledRow (X T ω)) z - reversePolynomial (scaledRow (X 0 ω)) z -
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        finiteHPDriftProposed n s (reversePolynomial (scaledRow (X r.toNNReal ω))) z)) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (hpPolynomialNoise X L z j)
        (hpPolynomialNoise_adapted hXa L z j) (hpPolynomialNoise_continuous hXc L z j) T ω) := by
  have ha (i : Fin n) : ∀ᵐ ω ∂P, ∀ a b : ℝ,
      IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (X r.toNNReal ω) i) volume a b := by
    filter_upwards [hint] with ω hω
    exact intervalIntegrable_timeExtension (g := fun t => hpFiniteDrift s (X t ω) i) (hω i)
  exact finiteHPPolynomial_ito_fixedTime s hn X hB hXa hXc ha
    (hpSDE_canonical_residual s X hB hXa hXc hSDE) L z T hs

end GLNSpde
