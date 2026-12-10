module

public import GLNSpde.Finite.ParticleIto
public import GLNSpde.Finite.PolynomialDerivatives
public import GLNSpde.Finite.PolynomialPath
import MatrixBougerol.GeneralContinuousVectorIto
import MatrixBougerol.ContinuousMatrixItoProduct
import MatrixBougerol.DeterministicExponentialIto

/-! The real and imaginary components of the finite reverse polynomial use
the checked finite-vector Itô formula with the actual canonical integrals.
This proves the finite stochastic evolution on a Brownian realization. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

/-- The scalar Itô integrand given by the indicated real projection of (48). -/
noncomputable def polynomialNoise (X : Process Ω (Fin n → ℝ))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) (t : Time) (ω : Ω) : ℝ :=
  L (glMartingaleCoefficient (X t ω) j z)

theorem polynomialNoise_adapted {X : Process Ω (Fin n → ℝ)} (hXa : StronglyAdapted F X)
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) : StronglyAdapted F (polynomialNoise X L z j) := by
  intro t
  exact (L.continuous.comp ((continuous_glMartingaleCoefficient j).comp
    (continuous_id.prodMk continuous_const))).comp_stronglyMeasurable (hXa t)

theorem polynomialNoise_continuous {X : Process Ω (Fin n → ℝ)}
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (L : ℂ →L[ℝ] ℝ) (z : ℂ) (j : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => polynomialNoise X L z j t ω) :=
  hXc.mono fun _ hc => L.continuous.comp ((continuous_glMartingaleCoefficient j).comp
    (hc.prodMk continuous_const))

private theorem diagonal_hessian_contraction (X : Process Ω (Fin n → ℝ))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (i j : Fin n) (t : Time) (ω : Ω) :
    vectorSecondPartial (fun x => L (reversePolynomial x z)) i j (X t ω) *
        (∑ k, diagonalDiffusion X i k t ω * diagonalDiffusion X j k t ω) = 0 := by
  by_cases h : i = j
  · subst j
    rw [vectorSecondPartial_reversePolynomial_self, zero_mul]
  · suffices (∑ k, diagonalDiffusion X i k t ω * diagonalDiffusion X j k t ω) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [diagonalDiffusion, h]
    · simp [diagonalDiffusion, hk]

private theorem glDrift_integral_projection
    (θ : ℝ) (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time) (x : Time → Fin n → ℝ) (hxc : Continuous x)
    (hx : ∀ i, IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (x r.toNNReal) i) volume 0 (T : ℝ))
    (hs : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → x r.toNNReal i = x r.toNNReal j → x r.toNNReal i = 0) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (fun y => L (reversePolynomial y z)) i (x r.toNNReal) *
        glFiniteDrift θ (x r.toNNReal) i) =
      L (∫ r in Ioc (0 : ℝ) (T : ℝ), glDrift θ (reversePolynomial (x r.toNNReal)) z) := by
  have hv := hxc.comp continuous_real_toNNReal
  have hd : Continuous (fun r : ℝ => glDrift θ (reversePolynomial (x r.toNNReal)) z) :=
    (continuous_glDrift_reversePolynomial θ).comp (hv.prodMk continuous_const)
  rw [← L.integral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hd.intervalIntegrable 0 T))]
  have hi (i : Fin n) : IntegrableOn (fun r : ℝ =>
      vectorPartial (fun y => L (reversePolynomial y z)) i (x r.toNNReal) *
        glFiniteDrift θ (x r.toNNReal) i) (Ioc (0 : ℝ) (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    have hpart : Continuous (fun r : ℝ =>
        vectorPartial (fun y => L (reversePolynomial y z)) i (x r.toNNReal)) := by
      simp_rw [vectorPartial_reversePolynomial]
      exact L.continuous.comp ((continuous_particleDerivative i).comp
        (hv.prodMk continuous_const))
    exact (hx i).continuousOn_mul hpart.continuousOn
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [hs] with r hr
  rw [← finiteGLDriftIdentity_of_nonzero_distinct θ (x r.toNNReal) hr z, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vectorPartial_reversePolynomial, mul_comm (L _)]
  exact (L.map_smul (glFiniteDrift θ (x r.toNNReal) i) (particleDerivative (x r.toNNReal) i z)).symm.trans
    (congrArg L (by rw [Complex.real_smul, mul_comm]))

variable [IsProbabilityMeasure P]

private theorem polynomialPartialIto_sum (X : Process Ω (Fin n → ℝ))
    (hB : isBrownianFamily P F B) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time) :
    let f : (Fin n → ℝ) → ℝ := fun x => L (reversePolynomial x z)
    let hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row z)
    (fun ω => ∑ i, ∑ j, partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
      (isBrownianFamily_increment_indep hB j) X hXa hXc (diagonalDiffusion X i j)
      (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) f hf i T ω) =ᵐ[P]
    (fun ω => ∑ j, driverIto hB j (polynomialNoise X L z j)
      (polynomialNoise_adapted hXa L z j) (polynomialNoise_continuous hXc L z j) T ω) := by
  dsimp only
  let f : (Fin n → ℝ) → ℝ := fun x => L (reversePolynomial x z)
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row z)
  let I (i j : Fin n) := partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
    (isBrownianFamily_increment_indep hB j) X hXa hXc (diagonalDiffusion X i j)
    (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) f hf i
  let J (j : Fin n) := driverIto hB j (polynomialNoise X L z j)
    (polynomialNoise_adapted hXa L z j) (polynomialNoise_continuous hXc L z j)
  have hs (i : Fin n) : I i i = J i := by
    unfold I J partialIto weightedLocalIto driverIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    change vectorPartial f i (X t ω) * diagonalDiffusion X i i t ω =
      polynomialNoise X L z i t ω
    simp only [f, vectorPartial_reversePolynomial, polynomialNoise, glMartingaleCoefficient]
    have he : diagonalDiffusion X i i t ω = X t ω i := by simp [diagonalDiffusion]
    rw [he, mul_comm (L _)]
    exact (L.map_smul (X t ω i) (particleDerivative (X t ω) i z)).symm.trans
      (congrArg L (by rw [Complex.real_smul, mul_comm]))
  have h₀ (i j : Fin n) : ∀ᵐ ω ∂P, j ≠ i → I i j T ω = 0 := by
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => (h hji).elim
    have hI : ∀ᵐ ω ∂P, ∀ t, I i j t ω = 0 := by
      unfold I partialIto weightedLocalIto
      apply MatrixBougerol.DeterministicExponentialIto.continuousLocalIto_of_zero
      intro t ω
      simp [diagonalDiffusion, hji]
    exact hI.mono fun _ h _ => h T
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h₀ i)] with ω hω
  change (∑ i, ∑ j, I i j T ω) = ∑ j, J j T ω
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, hs i]
  · exact fun j _ hj => hω i j hj
  · simp

/-- The fixed-time stochastic equation (46), projected onto either real
coordinate. The time-null collision hypothesis isolates the finite chamber
entrance input, and permits an arbitrary zero tail. The integrals use the
same real Brownian drivers as (7). -/
theorem finiteGLPolynomial_ito_fixedTime (θ : ℝ) (X : Process Ω (Fin n → ℝ))
    (hB : isBrownianFamily P F B) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (diagonalDiffusion X i j)
        (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) T ω))
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (T : Time)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → X r.toNNReal ω i = X r.toNNReal ω j → X r.toNNReal ω i = 0) :
    (fun ω => L (reversePolynomial (X T ω) z - reversePolynomial (X 0 ω) z -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), glDrift θ (reversePolynomial (X r.toNNReal ω)) z)) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (polynomialNoise X L z j)
        (polynomialNoise_adapted hXa L z j) (polynomialNoise_continuous hXc L z j) T ω) := by
  let f : (Fin n → ℝ) → ℝ := fun x => L (reversePolynomial x z)
  have hf : ContDiff ℝ 2 f := L.contDiff.comp (contDiff_reversePolynomial_row z)
  have h := continuous_vector_ito_C2_fixedTime (fun j t ω => B j ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun _ _ h s t _ => isBrownianFamily_cross_increment_indep hB h s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    X (fun t ω => glFiniteDrift θ (X t ω)) (diagonalDiffusion X) hXa hXc ha
    (diagonalDiffusion_adapted hXa) (diagonalDiffusion_continuous hXc) hXI f hf T
  have hnoise := polynomialPartialIto_sum X hB hXa hXc L z T
  filter_upwards [h, hnoise, hXc, ae_all_iff.mpr ha, hs] with ω hω hN hC hA hS
  have hdrift := glDrift_integral_projection θ L z T (fun t => X t ω) hC
    (fun i => hA i 0 (T : ℝ)) hS
  dsimp only [f] at hω hN
  simp only [diagonal_hessian_contraction X L z, integral_zero, Finset.sum_const_zero,
    mul_zero, add_zero] at hω
  rw [hN, hdrift] at hω
  change L (reversePolynomial (X T ω) z - reversePolynomial (X 0 ω) z - _) = _
  simp only [map_sub]
  linarith only [hω]

end GLNSpde
