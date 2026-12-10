import MatrixBougerol.CharacteristicIncrementLaw
import MatrixBougerol.BrownianCharacterizationAssembly

/-! A fixed-interval characterization of the multivariate Brownian increment
by the real trigonometric martingale identities, applicable to the weighted
path law through a finite horizon. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.CharacteristicIncrementLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem setIntegral_spectral_eq_of_trig
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (θ : ℝ) {s t : ℝ≥0} {A : Set Ω}
    (hc : (∫ w in A, Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) * Real.cos (θ * U t w) ∂P) =
      ∫ w in A, Real.exp (θ ^ 2 * (q : ℝ) * (s : ℝ) / 2) * Real.cos (θ * U s w) ∂P)
    (hs : (∫ w in A, Real.exp (θ ^ 2 * (q : ℝ) * (t : ℝ) / 2) * Real.sin (θ * U t w) ∂P) =
      ∫ w in A, Real.exp (θ ^ 2 * (q : ℝ) * (s : ℝ) / 2) * Real.sin (θ * U s w) ∂P) :
    (∫ w in A, spectralProcess q θ U t w ∂P) =
      ∫ w in A, spectralProcess q θ U s w ∂P := by
  let E (r : ℝ≥0) := Real.exp (θ ^ 2 * (q : ℝ) * (r : ℝ) / 2)
  let C (r : ℝ≥0) (w : Ω) := E r * Real.cos (θ * U r w)
  let S (r : ℝ≥0) (w : Ω) := E r * Real.sin (θ * U r w)
  have hbound (r : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1) :
      Integrable (fun w => E r * g (θ * U r w)) P := by
    refine Integrable.of_bound ?_ (E r) (Eventually.of_forall fun w => ?_)
    · have hcont : Continuous (fun u : ℝ => E r * g (θ * u)) :=
        continuous_const.mul (hg.comp (continuous_const.mul continuous_id))
      exact (hcont.comp_stronglyMeasurable ((hUa r).mono (ℱ.le r))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _)
  have hC (r : ℝ≥0) : Integrable (C r) P :=
    hbound r Real.continuous_cos Real.abs_cos_le_one
  have hS (r : ℝ≥0) : Integrable (S r) P :=
    hbound r Real.continuous_sin Real.abs_sin_le_one
  have hExp (r : ℝ≥0) (w : Ω) :
      spectralProcess q θ U r w = (C r w : ℂ) + Complex.I * (S r w : ℂ) := by
    rw [spectralProcess, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    dsimp only [C, S, E]
    push_cast
    ring
  have hI (r : ℝ≥0) : (∫ w in A, spectralProcess q θ U r w ∂P) =
      Complex.ofReal (∫ w in A, C r w ∂P) + Complex.I * Complex.ofReal (∫ w in A, S r w ∂P) := by
    simp_rw [hExp r]
    rw [integral_add (hC r).restrict.ofReal ((hS r).restrict.ofReal.const_mul _),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  change (∫ w in A, C t w ∂P) = (∫ w in A, C s w ∂P) at hc
  change (∫ w in A, S t w ∂P) = (∫ w in A, S s w ∂P) at hs
  rw [hI, hI, hc, hs]

/-- Only the conditional martingale identity between the two specified times is
needed for the increment characteristic function. -/
private theorem event_increment_characteristic_of_spectral_setIntegral
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (q : ℝ≥0) (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (hM : ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ w in A, spectralProcess q θ U t w ∂P) =
        ∫ w in A, spectralProcess q θ U s w ∂P)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, Complex.exp (((θ * (U t w - U s w) : ℝ) : ℂ) * Complex.I) ∂P) =
      (P.real A : ℂ) * Complex.exp (-(((q * (t-s) : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℝ)) := by
  have hMi (r : ℝ≥0) : Integrable (spectralProcess q θ U r) P := by
    change Integrable (fun w => Complex.exp
      (((θ ^ 2 * (q : ℝ) * (r : ℝ) / 2 : ℝ) : ℂ) + ((θ * U r w : ℝ) : ℂ) * Complex.I)) P
    simpa only [Complex.exp_add] using
      (integrable_character (P := P) _ ((hUa r).mono (ℱ.le r)) θ).const_mul
        (Complex.exp ((θ ^ 2 * (q : ℝ) * (r : ℝ) / 2 : ℝ) : ℂ))
  have hMa (r : ℝ≥0) : StronglyMeasurable[ℱ r] (spectralProcess q θ U r) := by
    have hcont : Continuous (fun x : ℝ => Complex.exp
        (((θ ^ 2 * (q : ℝ) * (r : ℝ) / 2 : ℝ) : ℂ) + ((θ * x : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact hcont.comp_stronglyMeasurable (hUa r)
  have hcond : P[spectralProcess q θ U t | ℱ s] =ᵐ[P] spectralProcess q θ U s := by
    symm
    exact ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hMi t)
      (fun _ _ _ => (hMi s).integrableOn) (fun B hB _ => (hM B hB).symm)
      (hMa s).aestronglyMeasurable
  let F : Ω → ℂ := fun w => Complex.exp
    (-((θ ^ 2 * (q : ℝ) * (t : ℝ) / 2 : ℝ) : ℂ) - ((θ * U s w : ℝ) : ℂ) * Complex.I)
  have hFa : StronglyMeasurable[ℱ s] F := by
    have hcont : Continuous (fun x : ℝ => Complex.exp
        (-((θ ^ 2 * (q : ℝ) * (t : ℝ) / 2 : ℝ) : ℂ) - ((θ * x : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact hcont.comp_stronglyMeasurable (hUa s)
  have he (w : Ω) : F w * spectralProcess q θ U t w =
      Complex.exp (((θ * (U t w - U s w) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [F, spectralProcess]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hg (w : Ω) : F w * spectralProcess q θ U s w =
      Complex.exp (-(((q * (t-s) : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℝ)) := by
    dsimp only [F, spectralProcess]
    rw [← Complex.exp_add]
    congr 1
    rw [NNReal.coe_mul, NNReal.coe_sub hst]
    push_cast
    ring
  have hXi := integrable_character (P := P) (fun w => U t w - U s w)
    (((hUa t).mono (ℱ.le t)).sub ((hUa s).mono (ℱ.le s))) θ
  have hPi : Integrable (fun w => F w * spectralProcess q θ U t w) P :=
    hXi.congr (Eventually.of_forall fun w => (he w).symm)
  have hp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hFa hPi (hMi t)
  have hce := condExp_congr_ae (m := ℱ s) (μ := P) (Eventually.of_forall he)
  have hf : P[fun w => Complex.exp (((θ * (U t w - U s w) : ℝ) : ℂ) * Complex.I) | ℱ s] =ᵐ[P]
      fun _ => Complex.exp (-(((q * (t-s) : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℝ)) := by
    filter_upwards [hp, hcond, hce] with w hpw hcw hcew
    change _ = F w * P[spectralProcess q θ U t | ℱ s] w at hpw
    rw [hcw] at hpw
    exact hcew.symm.trans (hpw.trans (hg w))
  rw [← setIntegral_condExp (ℱ.le s) hXi hA]
  rw [setIntegral_congr_ae (ℱ.le s A hA) (hf.mono fun _ h _ => h), integral_const]
  simp only [Measure.restrict_apply_univ, measureReal_def, Complex.real_smul]

/-- Real trigonometric compensation identities on every past event at the
specified times yield the full vector Gaussian increment law and independence
from the entire specified past. -/
theorem gaussianIncrement_of_trig_setIntegral
    {N : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hYa : StronglyAdapted ℱ Y) {s t : ℝ≥0} (hst : s ≤ t)
    (hCos : ∀ (θ : Fin N → ℝ) (A : Set Ω), MeasurableSet[ℱ s] A →
      (∫ w in A, Real.exp ((∑ i, θ i ^ 2) * (t : ℝ) / 2) *
        Real.cos (∑ i, θ i * Y t w i) ∂P) =
        ∫ w in A, Real.exp ((∑ i, θ i ^ 2) * (s : ℝ) / 2) *
          Real.cos (∑ i, θ i * Y s w i) ∂P)
    (hSin : ∀ (θ : Fin N → ℝ) (A : Set Ω), MeasurableSet[ℱ s] A →
      (∫ w in A, Real.exp ((∑ i, θ i ^ 2) * (t : ℝ) / 2) *
        Real.sin (∑ i, θ i * Y t w i) ∂P) =
        ∫ w in A, Real.exp ((∑ i, θ i ^ 2) * (s : ℝ) / 2) *
          Real.sin (∑ i, θ i * Y s w i) ∂P) :
    HasLaw (fun w => Y t w - Y s w) (Measure.pi (fun _ : Fin N => gaussianReal 0 (t-s))) P ∧
      Indep (MeasurableSpace.comap (fun w => Y t w - Y s w) inferInstance) (ℱ s) P := by
  have hYm (r : ℝ≥0) : StronglyMeasurable (Y r) := (hYa r).mono (ℱ.le r)
  apply gaussianLaw_and_indep_of_projection_event_laws (ℱ s) (ℱ.le s)
    _ (((hYm t).sub (hYm s)).measurable) (t-s)
  intro θ A hA
  let U (r : ℝ≥0) (w : Ω) := linearProjection θ (Y r w)
  let q := (∑ i, θ i ^ 2).toNNReal
  have hUa : StronglyAdapted ℱ U := fun r =>
    (linearProjection θ).continuous.comp_stronglyMeasurable (hYa r)
  have hU (r : ℝ≥0) (w : Ω) : U r w = ∑ i, θ i * Y r w i := linearProjection_apply θ _
  have hdiff : (fun w => ∑ i, θ i * (Y t w - Y s w) i) = fun w => U t w - U s w := by
    funext w
    rw [← linearProjection_apply, map_sub]
  change (P.restrict A).map (fun w => ∑ i, θ i * (Y t w - Y s w) i) =
    P A • gaussianReal 0 ((t-s) * q)
  rw [hdiff, mul_comm]
  apply map_restrict_eq_smul_gaussianReal _
    (((hUa t).mono (ℱ.le t)).sub ((hUa s).mono (ℱ.le s))).measurable (q*(t-s)) A
  intro v
  let β (i : Fin N) := v * θ i
  have hScaleU (r : ℝ≥0) (w : Ω) : (∑ i, β i * Y r w i) = v * U r w := by
    simp only [β, hU, Finset.mul_sum, mul_assoc]
  have hq : (q : ℝ) = ∑ i, θ i ^ 2 :=
    Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (θ i))
  have hScaleQ : (∑ i, β i ^ 2) = v ^ 2 * (q : ℝ) := by
    simp only [β, hq, mul_pow, Finset.mul_sum]
  apply event_increment_characteristic_of_spectral_setIntegral ℱ U hUa q v hst _ A hA
  intro B hB
  exact setIntegral_spectral_eq_of_trig ℱ U hUa q v
    (by simpa only [hScaleU, hScaleQ] using hCos β B hB)
    (by simpa only [hScaleU, hScaleQ] using hSin β B hB)

end ISDE.Finite
