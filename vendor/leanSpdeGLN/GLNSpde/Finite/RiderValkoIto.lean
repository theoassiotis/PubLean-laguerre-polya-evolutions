module

public import GLNSpde.Finite.RiderValkoPolynomial
public import GLNSpde.Finite.PolynomialDerivatives
public import GLNSpde.Finite.PolynomialPath
public import GLNSpde.Stochastic.ComplexCompensator
import MatrixBougerol.GeneralContinuousVectorIto
import MatrixBougerol.ContinuousMatrixItoProduct
import MatrixBougerol.DeterministicExponentialIto

/-! The finite Rider–Valkó polynomial Itô equation from the actual real Brownian
drivers. Rank division is transported through the spectral parameter. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums

namespace GLNSpde

open Draft

variable {n : ℕ}

noncomputable def rvItoDiffusion (x : Fin n → ℝ) (i : Fin n) : ℝ := x i

/-- The row and spectral ways of applying the source rank division agree. -/
theorem rvIto_reversePolynomial_scaled (x : Fin n → ℝ) (z : ℂ) :
    reversePolynomial x (z / n) = reversePolynomial (scaledRow x) z := by
  unfold reversePolynomial
  apply Finset.prod_congr rfl
  intro i _
  unfold scaledRow
  push_cast
  ring

private theorem rvIto_omitOne_scaled (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    omitOne x i (z / n) = omitOne (scaledRow x) i z := by
  unfold omitOne
  apply Finset.prod_congr rfl
  intro j _
  unfold scaledRow
  push_cast
  ring

/-- The particle derivative carries exactly one inverse-rank factor. -/
theorem rvIto_particleDerivative_scaled (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    particleDerivative x i (z / n) = (n : ℂ)⁻¹ * particleDerivative (scaledRow x) i z := by
  unfold particleDerivative
  rw [rvIto_omitOne_scaled]
  ring

/-- Use the original particles and the argument `z/N` in the Itô formula. -/
theorem rvIto_polynomial_drift_raw (ν : ℝ) (hn : n ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ i j, i ≠ j → x i = x j → x i = 0) (z : ℂ) :
    (∑ i, particleDerivative x i (z / n) * (rvFiniteDrift ν x i : ℂ)) =
      finiteRVDrift n ν (reversePolynomial (scaledRow x)) z := by
  have hs : ∀ i j, i ≠ j → scaledRow x i = scaledRow x j → scaledRow x i = 0 := by
    intro i j hij he
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have he' : x i = x j := (div_left_inj' hnR).mp he
    simp [scaledRow, hx i j hij he']
  change _ = rvDrift ν (reversePolynomial (scaledRow x)) z +
    z ^ 2 / (2 * (n : ℂ)) * deriv (reversePolynomial (scaledRow x)) z
  rw [← riderValko_finite_polynomial_drift ν n hn (scaledRow x) z hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [rvIto_particleDerivative_scaled]
  have hd : (n : ℂ)⁻¹ * (rvFiniteDrift ν x i : ℂ) =
      (glFiniteDrift (-ν) (scaledRow x) i + 1 / (2 * (n : ℝ)) : ℝ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal (rvFiniteDrift_scaledRow ν x i)
  calc
    _ = particleDerivative (scaledRow x) i z * ((n : ℂ)⁻¹ * (rvFiniteDrift ν x i : ℂ)) := by ring
    _ = _ := by rw [hd]

/-- The raw-coordinate real Brownian coefficient in the finite Rider–Valkó polynomial. -/
noncomputable def rvItoPolynomialCoefficient (x : Fin n → ℝ) (i : Fin n) (z : ℂ) : ℂ :=
  particleDerivative x i (z / n) * (rvItoDiffusion x i : ℂ)

theorem rvIto_polynomialCoefficient_eq_GL (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    rvItoPolynomialCoefficient x i z = glMartingaleCoefficient (scaledRow x) i z := by
  unfold rvItoPolynomialCoefficient rvItoDiffusion glMartingaleCoefficient
  rw [rvIto_particleDerivative_scaled]
  unfold scaledRow
  push_cast
  ring

theorem rvIto_polynomial_covariation_raw (x : Fin n → ℝ) (z w : ℂ) :
    (∑ i, rvItoPolynomialCoefficient x i z * rvItoPolynomialCoefficient x i w) =
      covariationDensity (reversePolynomial (scaledRow x)) z w := by
  simp_rw [rvIto_polynomialCoefficient_eq_GL]
  exact finiteGLCovariationIdentity_proved n (scaledRow x) z w

theorem continuous_rvItoDiffusion :
    Continuous (fun x : Fin n → ℝ => fun i => rvItoDiffusion x i) := continuous_id

theorem continuous_rvItoPolynomialCoefficient (z : ℂ) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => rvItoPolynomialCoefficient x i z) :=
  ((continuous_particleDerivative i).comp (continuous_id.prodMk continuous_const)).mul
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_rvItoDiffusion))

theorem continuous_rvItoPolynomial_drift (ν : ℝ) (z : ℂ) :
    Continuous (fun x : Fin n → ℝ => finiteRVDrift n ν (reversePolynomial (scaledRow x)) z) := by
  have hscale : Continuous (scaledRow : (Fin n → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i => (continuous_apply i).div_const _
  have rvIto : Continuous (fun x : Fin n → ℝ => reversePolynomial x z) :=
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
  have h : Continuous (fun x : Fin n → ℝ => finiteRVDrift n ν (reversePolynomial x) z) := by
    unfold finiteRVDrift rvDrift
    fun_prop
  exact h.comp hscale

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ}

theorem rvIto_noise_adapted {X : Process Ω (Fin n → ℝ)} (hXa : StronglyAdapted F X) :
    StronglyAdapted F (fun t ω => fun i => rvItoDiffusion (X t ω) i) := fun t =>
  continuous_rvItoDiffusion.comp_stronglyMeasurable (hXa t)

theorem rvIto_noise_continuous {X : Process Ω (Fin n → ℝ)}
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => fun i => rvItoDiffusion (X t ω) i) :=
  hXc.mono fun _ hc => continuous_rvItoDiffusion.comp hc

/-- An arbitrary real projection covers both real coordinates of the complex equation. -/
noncomputable def rvItoPolynomialNoise (X : Process Ω (Fin n → ℝ))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) (t : Time) (ω : Ω) : ℝ :=
  L (rvItoPolynomialCoefficient (X t ω) j z)

theorem rvItoPolynomialNoise_adapted {X : Process Ω (Fin n → ℝ)} (hXa : StronglyAdapted F X)
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) : StronglyAdapted F (rvItoPolynomialNoise X L z j) := fun t =>
  (L.continuous.comp (continuous_rvItoPolynomialCoefficient z j)).comp_stronglyMeasurable (hXa t)

theorem rvItoPolynomialNoise_continuous {X : Process Ω (Fin n → ℝ)}
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => rvItoPolynomialNoise X L z j t ω) :=
  hXc.mono fun _ hc => (L.continuous.comp (continuous_rvItoPolynomialCoefficient z j)).comp hc

private theorem rvIto_diagonal_hessian_zero (X : Process Ω (Fin n → ℝ))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (i j : Fin n) (t : Time) (ω : Ω) :
    vectorSecondPartial (fun x => L (reversePolynomial x (z / n))) i j (X t ω) *
      (∑ k, diagonalDiffusion (fun t ω => fun i => rvItoDiffusion (X t ω) i) i k t ω *
        diagonalDiffusion (fun t ω => fun i => rvItoDiffusion (X t ω) i) j k t ω) = 0 := by
  by_cases hij : i = j
  · subst j
    rw [vectorSecondPartial_reversePolynomial_self, zero_mul]
  · suffices (∑ k, diagonalDiffusion (fun t ω => fun i => rvItoDiffusion (X t ω) i) i k t ω *
        diagonalDiffusion (fun t ω => fun i => rvItoDiffusion (X t ω) i) j k t ω) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [diagonalDiffusion, hij]
    · simp [diagonalDiffusion, hk]

variable [IsProbabilityMeasure P]

private theorem rvIto_partialIto_sum (X : Process Ω (Fin n → ℝ)) (hB : isBrownianFamily P F B)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time) :
    let V := fun t ω => fun i => rvItoDiffusion (X t ω) i
    let f := fun x : Fin n → ℝ => L (reversePolynomial x (z / n))
    let hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row (z / n))
    (fun ω => ∑ i, ∑ j, partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
      (isBrownianFamily_increment_indep hB j) X hXa hXc (diagonalDiffusion V i j)
      (diagonalDiffusion_adapted (rvIto_noise_adapted hXa) i j)
      (diagonalDiffusion_continuous (rvIto_noise_continuous hXc) i j) f hf i T ω) =ᵐ[P]
    (fun ω => ∑ j, driverIto hB j (rvItoPolynomialNoise X L z j)
      (rvItoPolynomialNoise_adapted hXa L z j) (rvItoPolynomialNoise_continuous hXc L z j) T ω) := by
  dsimp only
  let V := fun t ω => fun i => rvItoDiffusion (X t ω) i
  let f := fun x : Fin n → ℝ => L (reversePolynomial x (z / n))
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row (z / n))
  let I (i j : Fin n) := partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
    (isBrownianFamily_increment_indep hB j) X hXa hXc (diagonalDiffusion V i j)
    (diagonalDiffusion_adapted (rvIto_noise_adapted hXa) i j)
    (diagonalDiffusion_continuous (rvIto_noise_continuous hXc) i j) f hf i
  let J (j : Fin n) := driverIto hB j (rvItoPolynomialNoise X L z j)
    (rvItoPolynomialNoise_adapted hXa L z j) (rvItoPolynomialNoise_continuous hXc L z j)
  have hdiag (i : Fin n) : I i i = J i := by
    unfold I J partialIto weightedLocalIto driverIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    change vectorPartial f i (X t ω) * diagonalDiffusion V i i t ω = rvItoPolynomialNoise X L z i t ω
    simp only [f, vectorPartial_reversePolynomial, rvItoPolynomialNoise, rvItoPolynomialCoefficient]
    have he : diagonalDiffusion V i i t ω = rvItoDiffusion (X t ω) i := by simp [diagonalDiffusion, V]
    rw [he, mul_comm (L _)]
    exact (L.map_smul (rvItoDiffusion (X t ω) i) (particleDerivative (X t ω) i (z / n))).symm.trans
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

private theorem rvIto_drift_integral_projection (ν : ℝ) (hn : n ≠ 0) (x : Time → Fin n → ℝ)
    (hxc : Continuous x) (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (ha : ∀ i, IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (x r.toNNReal) i) volume 0 (T : ℝ))
    (hs : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), ∀ i j, i ≠ j → x r.toNNReal i = x r.toNNReal j → x r.toNNReal i = 0) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (fun y => L (reversePolynomial y (z / n))) i (x r.toNNReal) *
        rvFiniteDrift ν (x r.toNNReal) i) =
      L (∫ r in Ioc (0 : ℝ) (T : ℝ),
        finiteRVDrift n ν (reversePolynomial (scaledRow (x r.toNNReal))) z) := by
  have hv := hxc.comp continuous_real_toNNReal
  have hd : Continuous (fun r : ℝ =>
      finiteRVDrift n ν (reversePolynomial (scaledRow (x r.toNNReal))) z) :=
    (continuous_rvItoPolynomial_drift (n := n) ν z).comp hv
  rw [← L.integral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hd.intervalIntegrable 0 T))]
  have hi (i : Fin n) : IntegrableOn (fun r : ℝ =>
      vectorPartial (fun y => L (reversePolynomial y (z / n))) i (x r.toNNReal) *
        rvFiniteDrift ν (x r.toNNReal) i) (Ioc (0 : ℝ) (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    have rvItoart : Continuous (fun r : ℝ =>
        vectorPartial (fun y => L (reversePolynomial y (z / n))) i (x r.toNNReal)) := by
      simp_rw [vectorPartial_reversePolynomial]
      exact L.continuous.comp ((continuous_particleDerivative i).comp (hv.prodMk continuous_const))
    exact (ha i).continuousOn_mul rvItoart.continuousOn
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [hs] with r hr
  rw [← rvIto_polynomial_drift_raw ν hn (x r.toNNReal) hr z, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vectorPartial_reversePolynomial, mul_comm (L _)]
  exact (L.map_smul (rvFiniteDrift ν (x r.toNNReal) i) (particleDerivative (x r.toNNReal) i (z / n))).symm.trans
    (congrArg L (by rw [Complex.real_smul, mul_comm]))

/-- The finite Rider–Valkó polynomial equation on the original Rider–Valkó Brownian
realization. Separation is required only for almost every time on the
integration window. In particular an initially tied row is permitted. -/
theorem finiteRVPolynomial_ito_fixedTime (ν : ℝ) (hn : n ≠ 0)
    (X : Process Ω (Fin n → ℝ)) (hB : isBrownianFamily P F B)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ a b : ℝ,
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (X r.toNNReal ω) i) volume a b)
    (hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), rvFiniteDrift ν (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j
        (diagonalDiffusion (fun t ω => fun i => rvItoDiffusion (X t ω) i) i j)
        (diagonalDiffusion_adapted (rvIto_noise_adapted hXa) i j)
        (diagonalDiffusion_continuous (rvIto_noise_continuous hXc) i j) T ω))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → X r.toNNReal ω i = X r.toNNReal ω j → X r.toNNReal ω i = 0) :
    (fun ω => L (reversePolynomial (scaledRow (X T ω)) z - reversePolynomial (scaledRow (X 0 ω)) z -
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        finiteRVDrift n ν (reversePolynomial (scaledRow (X r.toNNReal ω))) z)) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (rvItoPolynomialNoise X L z j)
        (rvItoPolynomialNoise_adapted hXa L z j) (rvItoPolynomialNoise_continuous hXc L z j) T ω) := by
  let f := fun x : Fin n → ℝ => L (reversePolynomial x (z / n))
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row (z / n))
  let V := fun t ω => fun i => rvItoDiffusion (X t ω) i
  have h := continuous_vector_ito_C2_fixedTime (fun j t ω => B j ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun _ _ h a b _ => isBrownianFamily_cross_increment_indep hB h a b)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    X (fun t ω => rvFiniteDrift ν (X t ω)) (diagonalDiffusion V) hXa hXc ha
    (diagonalDiffusion_adapted (rvIto_noise_adapted hXa))
    (diagonalDiffusion_continuous (rvIto_noise_continuous hXc)) hXI f hf T
  have hnoise := rvIto_partialIto_sum X hB hXa hXc L z T
  filter_upwards [h, hnoise, hXc, ae_all_iff.mpr ha, hs] with ω hω hN hC hA hS
  have hdrift := rvIto_drift_integral_projection ν hn (fun t => X t ω) hC L z T
    (fun i => hA i 0 (T : ℝ)) hS
  dsimp only [f, V] at hω hN
  simp only [rvIto_diagonal_hessian_zero X L z, integral_zero, Finset.sum_const_zero,
    mul_zero, add_zero] at hω
  rw [hN, hdrift] at hω
  simp_rw [rvIto_reversePolynomial_scaled] at hω
  change L (_ - _ - _) = _
  simp only [map_sub]
  linarith only [hω]

/-- The actual dyadic weak Rider–Valkó equation yields the canonical diagonal
integrals used by the finite-vector Itô formula, on the same Brownian basis. -/
theorem rvItoSDE_canonical_residual (ν : ℝ) (X : Process Ω (Fin n → ℝ))
    (hB : isBrownianFamily P F B) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hSDE : ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => rvItoDiffusion (X t ω) i) (fun t ω => B i ω t) T k) atTop
      (fun ω => X T ω i - X 0 ω i - timeIntegral (fun t => rvFiniteDrift ν (X t ω) i) T))
    (i : Fin n) (T : Time) :
    (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), rvFiniteDrift ν (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j
        (diagonalDiffusion (fun t ω => fun i => rvItoDiffusion (X t ω) i) i j)
        (diagonalDiffusion_adapted (rvIto_noise_adapted hXa) i j)
        (diagonalDiffusion_continuous (rvIto_noise_continuous hXc) i j) T ω) := by
  let V := fun t ω => fun i => rvItoDiffusion (X t ω) i
  have hVa := rvIto_noise_adapted hXa
  have hVc := rvIto_noise_continuous hXc
  have hI := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun t ω => rvItoDiffusion (X t ω) i)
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
  change continuousLocalIto _ F _ _ (fun t ω => rvItoDiffusion (X t ω) i) _ _ T ω =
    ∑ j, driverIto hB j (diagonalDiffusion V i j) (diagonalDiffusion_adapted hVa i j)
      (diagonalDiffusion_continuous hVc i j) T ω
  rw [Finset.sum_eq_single i]
  · have he : diagonalDiffusion V i i = fun t ω => rvItoDiffusion (X t ω) i := by
      funext t ω
      simp [diagonalDiffusion, V]
    simp only [driverIto, he]
  · exact fun j _ hj => hω j hj
  · simp

/-- The finite Rider–Valkó polynomial equation follows from the original dyadic
weak equation. Every stochastic term uses the supplied original drivers. -/
theorem finiteRVPolynomial_ito_of_dyadic (ν : ℝ) (hn : n ≠ 0)
    (X : Process Ω (Fin n → ℝ)) (hB : isBrownianFamily P F B)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hint : ∀ᵐ ω ∂P, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (X r.toNNReal ω) i) volume 0 (T : ℝ))
    (hSDE : ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => rvItoDiffusion (X t ω) i) (fun t ω => B i ω t) T k) atTop
      (fun ω => X T ω i - X 0 ω i - timeIntegral (fun t => rvFiniteDrift ν (X t ω) i) T))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → X r.toNNReal ω i = X r.toNNReal ω j → X r.toNNReal ω i = 0) :
    (fun ω => L (reversePolynomial (scaledRow (X T ω)) z - reversePolynomial (scaledRow (X 0 ω)) z -
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        finiteRVDrift n ν (reversePolynomial (scaledRow (X r.toNNReal ω))) z)) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (rvItoPolynomialNoise X L z j)
        (rvItoPolynomialNoise_adapted hXa L z j) (rvItoPolynomialNoise_continuous hXc L z j) T ω) := by
  have ha (i : Fin n) : ∀ᵐ ω ∂P, ∀ a b : ℝ,
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (X r.toNNReal ω) i) volume a b := by
    filter_upwards [hint] with ω hω
    exact intervalIntegrable_timeExtension (g := fun t => rvFiniteDrift ν (X t ω) i) (hω i)
  exact finiteRVPolynomial_ito_fixedTime ν hn X hB hXa hXc ha
    (rvItoSDE_canonical_residual ν X hB hXa hXc hSDE) L z T hs

end GLNSpde
