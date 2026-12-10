import GLNSpde.Finite.GLFiniteLogarithmicJets
import GLNSpde.Finite.ParticleIto
import GLNSpde.Stochastic.CanonicalScalarIto
import GLNSpde.Entire.GLLogarithmicDriftContinuity
import MatrixBougerol.ContinuousMatrixItoProduct

/-! Apply the checked scalar Itô formula to the rational spectral term of
each actual GL coordinate, then use the differentiated polynomial identity. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace GLNSpde
open Draft LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

/-- The scaled GL rational integrand is the scalar Brownian coefficient
appearing in the differentiated normalized polynomial bracket. -/
noncomputable def glLogNoise (Z : Process Ω (Fin n → ℝ)) (z : ℂ) (i : Fin n) : Process Ω ℂ :=
  fun t w => glLogParticleNoise (Z t w i) z

theorem glLogNoise_adapted {Z : Process Ω (Fin n → ℝ)} (hZa : StronglyAdapted F Z)
    (z : ℂ) (hz : z.im ≠ 0) (i : Fin n) : StronglyAdapted F (glLogNoise Z z i) := by
  intro t
  exact (continuous_glLogParticleNoise z hz).comp_stronglyMeasurable
    ((continuous_apply i).comp_stronglyMeasurable (hZa t))

omit [IsProbabilityMeasure P] in
theorem glLogNoise_continuous {Z : Process Ω (Fin n → ℝ)}
    (hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w))
    (z : ℂ) (hz : z.im ≠ 0) (i : Fin n) : ∀ᵐ w ∂P, Continuous (fun t => glLogNoise Z z i t w) :=
  hZc.mono fun _ hw => (continuous_glLogParticleNoise z hz).comp ((continuous_apply i).comp hw)

set_option maxHeartbeats 1250000 in
/-- For either real projection, the finite logarithmic residual is the
sum of the canonical local Itô integrals of the rational coefficients. -/
theorem finiteGLLog_ito_fixedTime (θ : ℝ) (hn : 0 < n) (Y : Ω → Path (WPlus n))
    (hB : isBrownianFamily P F B)
    (hY : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun w => Y w t))
    (hInt : ∀ᵐ w ∂P, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y w r.toNNReal).val i) volume 0 (T : ℝ))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun r w => (Y w r).val i) (fun r w => B i w r) t k) atTop
      (fun w => (Y w t).val i - (Y w 0).val i - timeIntegral (fun r => glFiniteDrift θ (Y w r).val i) t))
    (hStrict : ∀ᵐ w ∂P, ∀ t : Time, StrictAnti (Y w t).val)
    (Q : ℂ →L[ℝ] ℝ) (z : ℂ) (hz : z.im ≠ 0) (T : Time) :
    let Z : Process Ω (Fin n → ℝ) := fun t w => scaledRow (Y w t).val
    let hZa := stronglyAdapted_scaledRow Y hY
    let hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w) := ae_of_all _ (continuous_scaledRow_path Y)
    (fun w => Q (entireLogDerivative (reversePolynomialEntire (Z T w)) z -
      entireLogDerivative (reversePolynomialEntire (Z 0 w)) z -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), deriv (glLogarithmicDrift θ (reversePolynomialEntire (Z r.toNNReal w))) z))
      =ᵐ[P] fun w => ∑ i, driverIto hB i (fun t ω => Q (glLogNoise Z z i t ω))
        (fun t => Q.continuous.comp_stronglyMeasurable (glLogNoise_adapted hZa z hz i t))
        ((glLogNoise_continuous hZc z hz i).mono (fun _ h => Q.continuous.comp h)) T w := by
  dsimp only
  let Z : Process Ω (Fin n → ℝ) := fun t w => scaledRow (Y w t).val
  let hZa := stronglyAdapted_scaledRow Y hY
  let hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w) := ae_of_all _ (continuous_scaledRow_path Y)
  let f : ℝ → ℝ := fun x => Q (glLogParticleObservation z x)
  have hf := contDiff_glLogParticleObservation z hz Q
  let I (i : Fin n) := driverIto hB i (fun t ω => Q (glLogNoise Z z i t ω))
    (fun t => Q.continuous.comp_stronglyMeasurable (glLogNoise_adapted hZa z hz i t))
    ((glLogNoise_continuous hZc z hz i).mono (fun _ h => Q.continuous.comp h))
  have ha : ∀ᵐ w ∂P, ∀ i (s t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Z r.toNNReal w) i) volume s t := by
    filter_upwards [hInt] with w hw i s t
    simp only [Z, glFiniteDrift_scaledRow]
    exact (intervalIntegrable_timeExtension (g := fun r => glFiniteDrift θ (Y w r).val i)
      (hw i) s t).const_mul _
  have hScalar (i : Fin n) : ∀ᵐ w ∂P, ∀ t : Time,
      f (Z t w i) - f (Z 0 w i) = I i t w +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv f (Z r.toNNReal w i) * glFiniteDrift θ (Z r.toNNReal w) i) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ), iteratedDeriv 2 f (Z r.toNNReal w i) * (Z r.toNNReal w i)^2 := by
    let U : Process Ω ℝ := fun t w => Z t w i
    have hUa : StronglyAdapted F U := fun t => (continuous_apply i).comp_stronglyMeasurable (hZa t)
    have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) := hZc.mono fun _ h => (continuous_apply i).comp h
    have h := canonical_scalar_ito_C2_continuous (hB.2.2.1 i) F
      (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
      U (fun t w => glFiniteDrift θ (Z t w) i) U hUa hUc (ha.mono fun _ h => h i)
      hUa hUc (fun t => scaledGLSDE_diagonal_residual θ Y hB hY hSDE i t) f hf
    have hNoise : (fun t w => deriv f (U t w) * U t w) = fun t w => Q (glLogNoise Z z i t w) := by
      funext t w
      rw [(glLogParticleObservation_jets z hz Q (U t w)).1, mul_comm]
      change U t w • Q (-1 / (1 - z * (U t w : ℂ))^2) = _
      rw [← Q.map_smul]
      congr 1
      change (U t w : ℂ) * (-1 / (1 - z * (U t w : ℂ))^2) = -(U t w : ℂ) / (1 - z * (U t w : ℂ))^2
      ring
    filter_upwards [h] with w hw t
    have he := hw t
    have hc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    have hLa : StronglyAdapted F (fun s w => deriv f (U s w) * U s w) := fun s =>
      (hc.comp_stronglyMeasurable (hUa s)).mul (hUa s)
    have hLc : ∀ᵐ w ∂P, Continuous (fun s => deriv f (U s w) * U s w) :=
      hUc.mono fun _ hw => (hc.comp hw).mul hw
    have hI : continuousLocalIto (hB.2.2.1 i) F
        (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
        (fun s w => deriv f (U s w) * U s w) hLa hLc = I i := by
      unfold I driverIto
      exact MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
        _ _ _ _ _ _ _ _ _ _ hNoise
    rw [hI] at he
    exact he
  filter_upwards [ae_all_iff.mpr hScalar, ha, hStrict] with w hEq hIntegrable hS
  let u (t : Time) := Z t w
  have hu := continuous_scaledRow_path Y w
  let q (r : ℝ) (i : Fin n) := deriv f (u r.toNNReal i) * glFiniteDrift θ (u r.toNNReal) i
  let a (r : ℝ) (i : Fin n) := iteratedDeriv 2 f (u r.toNNReal i) * (u r.toNNReal i)^2
  have hq (i : Fin n) : IntegrableOn (fun r => q r i) (Ioc 0 (T:ℝ)) := by
    have hc := (hf.continuous_deriv (by norm_num)).comp
      (((continuous_apply i).comp hu).comp continuous_real_toNNReal)
    exact ((hIntegrable i 0 T).continuousOn_mul hc.continuousOn).1
  have hA (i : Fin n) : IntegrableOn (fun r => a r i) (Ioc 0 (T:ℝ)) := by
    have hC := ((continuous_apply i).comp hu).comp continuous_real_toNNReal
    exact (((hf.continuous_iteratedDeriv 2 le_rfl).comp hC).mul (hC.pow 2)).integrableOn_Ioc
  have hc (r : ℝ) : (∑ i, q r i) + (1/2:ℝ) * ∑ i, a r i =
      Q (deriv (glLogarithmicDrift θ (reversePolynomialEntire (u r.toNNReal))) z) := by
    have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hDistinct : Function.Injective (u r.toNNReal) := by
      intro i j he
      apply (hS r.toNNReal).injective
      exact (div_left_inj' hN).mp he
    rw [deriv_glLogarithmicDrift_reversePolynomial θ (u r.toNNReal)
      (fun i j hij he => (hij (hDistinct he)).elim) hz, Finset.mul_sum,
      ← Finset.sum_add_distrib, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [q, a, f]
    rw [(glLogParticleObservation_jets z hz Q (u r.toNNReal i)).1,
      (glLogParticleObservation_jets z hz Q (u r.toNNReal i)).2]
    have hsmul (x : ℂ) (c : ℝ) : Q x * c = Q ((c : ℂ) * x) := by
      change Q x * c = Q (c • x)
      rw [Q.map_smul]
      exact mul_comm _ _
    rw [hsmul, hsmul, mul_comm (1 / 2 : ℝ), hsmul, ← map_add]
    congr 1
    push_cast
    ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => hEq i T)
  change (∑ i, (f (u T i) - f (u 0 i))) =
    ∑ i, (I i T w + (∫ r in Ioc (0:ℝ) (T:ℝ), q r i) +
      (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), a r i) at hsum
  have hQ : IntegrableOn (fun r => ∑ i, q r i) (Ioc 0 (T:ℝ)) :=
    integrable_finsetSum _ fun i _ => hq i
  have hV : IntegrableOn (fun r => (1/2:ℝ) * ∑ i, a r i) (Ioc 0 (T:ℝ)) :=
    (integrable_finsetSum _ fun i _ => hA i).const_mul _
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← integral_finsetSum _ (fun i _ => hq i), ← integral_finsetSum _ (fun i _ => hA i),
    ← integral_const_mul, add_assoc, ← integral_add hQ hV] at hsum
  simp_rw [hc] at hsum
  have hBurgers : Continuous (fun r : ℝ => deriv (glLogarithmicDrift θ (reversePolynomialEntire (u r.toNNReal))) z) := by
    have hP := continuous_reversePolynomialEntire.comp (hu.comp continuous_real_toNNReal)
    apply continuousOn_univ.mp
    exact (continuousOn_deriv_glLogarithmicDrift θ z).comp hP.continuousOn (fun r _ =>
      reversePolynomial_ne_zero_of_im_ne_zero (u r.toNNReal) hz)
  have hI : IntegrableOn (fun r : ℝ => deriv (glLogarithmicDrift θ (reversePolynomialEntire (u r.toNNReal))) z)
      (Ioc 0 (T:ℝ)) := hBurgers.integrableOn_Ioc
  rw [Q.integral_comp_comm hI] at hsum
  change Q (_ - _ - _) = ∑ i, I i T w
  rw [map_sub, map_sub, entireLogDerivative_reversePolynomial _ (reversePolynomial_ne_zero_of_im_ne_zero _ hz),
    entireLogDerivative_reversePolynomial _ (reversePolynomial_ne_zero_of_im_ne_zero _ hz), map_sum, map_sum]
  change (∑ i, f (u T i)) - (∑ i, f (u 0 i)) - Q (∫ r in Ioc (0:ℝ) (T:ℝ),
    deriv (glLogarithmicDrift θ (reversePolynomialEntire (u r.toNNReal))) z) = ∑ i, I i T w
  exact sub_eq_iff_eq_add.mpr hsum

end GLNSpde
