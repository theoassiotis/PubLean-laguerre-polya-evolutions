import ISDE.Finite.ScalarAffineFlow

/-! Dynkin's identity for the actual scalar transition law of
arXiv:2408.00717v2, equations (76)–(77). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- The scalar generator with drift slope `b` and immigration coefficient
`1/2`. -/
noncomputable def scalarAffineGenerator (b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (y ^ 2 / 2) * iteratedDeriv 2 f y + (b * y + 1 / 2) * deriv f y

theorem scalarAffineGenerator_paper (η : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    scalarAffineGenerator (1 - η / 2 - (N : ℝ)) f = scalarGenerator η N f := by
  funext y
  simp only [scalarAffineGenerator, scalarGenerator, iteratedDeriv_one]

private theorem continuous_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) := by
  simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)

theorem continuous_scalarAffineGenerator (b : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (scalarAffineGenerator b f) :=
  (((continuous_id.pow 2).div_const 2).mul
    (hf.continuous_iteratedDeriv' 2)).add
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (continuous_deriv_of_contDiff_two hf))

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_horizonIntegrand_of_bound
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {H : ℝ≥0 → Ω → ℝ}
    (hHa : StronglyAdapted ℱ H) (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (C T : ℝ≥0) (hC : ∀ t ω, ‖H t ω‖ ≤ (C : ℝ)) :
    Integrable (horizonIntegrand H T) (volume.prod P) := by
  have hi : Integrable ((itoTimeWindow (Ω := Ω) T).indicator (fun _ => (C : ℝ)))
      (volume.prod P) := by
    rw [integrable_indicator_iff (itoTimeWindow_measurable T)]
    exact integrableOn_const (itoTimeWindow_measure_ne_top T)
  have hmeas := (horizonIntegrand_memLp_two ℱ H hHa hHc C T
    (Eventually.of_forall fun ω t => hC t ω)).aestronglyMeasurable
  apply hi.mono' hmeas
  filter_upwards with z
  by_cases hz : z ∈ itoTimeWindow T
  · simpa only [horizonIntegrand, indicator_of_mem hz] using hC z.1.toNNReal z.2
  · simp [horizonIntegrand, hz]

omit [MeasurableSpace Ω] in
theorem horizonIntegrand_integral_left (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    (∫ r : ℝ, horizonIntegrand H T (r, ω)) = ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω := by
  rw [← integral_indicator measurableSet_Ioc]
  rfl

omit [IsProbabilityMeasure P] in
theorem horizonIntegrand_integral_right (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (r : ℝ) :
    (∫ ω, horizonIntegrand H T (r, ω) ∂P) =
      (Ioc (0 : ℝ) (T : ℝ)).indicator (fun y => ∫ ω, H y.toNNReal ω ∂P) r := by
  by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
  · rw [indicator_of_mem hr]
    apply integral_congr_ae
    filter_upwards with ω
    exact indicator_of_mem (show (r, ω) ∈ itoTimeWindow T from hr) _
  · rw [indicator_of_notMem hr]
    have hz (ω : Ω) : horizonIntegrand H T (r, ω) = 0 :=
      indicator_of_notMem (show (r, ω) ∉ itoTimeWindow T from hr) _
    simp_rw [hz, integral_zero]

/-- Dynkin's identity for the affine diffusion, on its original clock and
with the fixed-time kernels of its actual scalar Itô equation. -/
theorem scalarAffineTransitionKernel_dynkin (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (T : ℝ≥0) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (Cf Cσ CL : ℝ≥0) (hF : ∀ y, ‖f y‖ ≤ (Cf : ℝ))
    (hσ : ∀ y, ‖y * deriv f y‖ ≤ (Cσ : ℝ))
    (hL : ∀ y, ‖scalarAffineGenerator b f y‖ ≤ (CL : ℝ)) :
    ∫ y, f y ∂scalarAffineTransitionKernel D b T x =
      f x + ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ y, scalarAffineGenerator b f y ∂scalarAffineTransitionKernel D b r.toNNReal x := by
  let X := scalarAffineProcess b x (D.B 0)
  let a : ℝ≥0 → Ω → ℝ := fun t ω => b * X t ω + 1 / 2
  let L : ℝ≥0 → Ω → ℝ := fun t ω => scalarAffineGenerator b f (X t ω)
  let driftIntegral := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal ω
  have hXa := stronglyAdapted_scalarAffineProcess b x (D.adapted 0)
  have hXc := ae_continuous_scalarAffineProcess b x (D.brownian 0).cont
  have hX0 := ae_scalarAffineProcess_initial b x (D.brownian 0).cont
    (D.brownian 0).eval_zero_ae_eq_zero
  have hXaInt : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    hXc.mono fun _ hc s t =>
      (((continuous_const.mul hc).add continuous_const).comp
        continuous_real_toNNReal).intervalIntegrable s t
  have hXI (S : ℝ≥0) :
      (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
        continuousLocalIto (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0) X hXa hXc S := by
    filter_upwards [scalarAffineProcess_sde D b x, hX0] with ω hEq h0
    change X 0 ω = x at h0
    rw [h0]
    linarith only [hEq S]
  obtain ⟨J, _, _, ⟨G, hG, hJG⟩, hIto⟩ :=
    scalar_ito_C2_continuous (D.brownian 0) D.filtration (D.adapted 0) (D.independent 0)
      X a X hXa hXc hXaInt hXa hXc hXI f hf
  let k : ℕ := ⌈(Cσ : ℝ)⌉₊
  have hCutoff : J T =ᵐ[P] G k T := by
    filter_upwards [hJG] with ω hω
    apply hω T k _ T le_rfl
    intro s _
    rw [mul_comm]
    exact (hσ _).trans (Nat.le_ceil _)
  have hMean := (integral_congr_ae hCutoff).trans
    (ito_terminal_characterization_zero_mean (D.brownian 0).toIsPreBrownianReal
      D.filtration (D.adapted 0) (D.independent 0) _ (G k)
      (hG k).2.1 (hG k).2.2.2.2 T)
  have hfd := continuous_deriv_of_contDiff_two hf
  have hfdd := hf.continuous_iteratedDeriv' 2
  have hLc := continuous_scalarAffineGenerator b hf
  have hLa : StronglyAdapted D.filtration L := fun t => hLc.comp_stronglyMeasurable (hXa t)
  have hLH : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) :=
    hXc.mono fun _ hc => hLc.comp hc
  have hH := integrable_horizonIntegrand_of_bound hLa hLH CL T (fun _ _ => hL _)
  have hD : Integrable driftIntegral P := by
    simpa only [driftIntegral, horizonIntegrand_integral_left] using hH.integral_prod_right
  have hT : StronglyMeasurable (X T) := (hXa T).mono (D.filtration.le T)
  have hfInt : Integrable (fun ω => f (X T ω)) P :=
    (integrable_const (Cf : ℝ)).mono' (hf.continuous.comp_stronglyMeasurable hT).aestronglyMeasurable
      (Eventually.of_forall fun ω => hF (X T ω))
  have hResidual : (fun ω => f (X T ω) - f x - driftIntegral ω) =ᵐ[P] J T := by
    filter_upwards [hIto, hX0, hXc] with ω hi h0 hc
    have hXω := hc.comp continuous_real_toNNReal
    have h1 : IntegrableOn (fun r : ℝ => deriv f (X r.toNNReal ω) * a r.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      exact ((hfd.comp hXω).mul ((continuous_const.mul hXω).add continuous_const)).intervalIntegrable 0 T
    have h2 : IntegrableOn (fun r : ℝ =>
        (1 / 2 : ℝ) * (iteratedDeriv 2 f (X r.toNNReal ω) * X r.toNNReal ω ^ 2))
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      exact (continuous_const.mul ((hfdd.comp hXω).mul (hXω.pow 2))).intervalIntegrable 0 T
    have hTime :
        (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω) +
          (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            iteratedDeriv 2 f (X r.toNNReal ω) * X r.toNNReal ω ^ 2) = driftIntegral ω := by
      rw [← integral_const_mul, ← integral_add h1 h2]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp only [a, L, scalarAffineGenerator]
      ring
    have hh := hi T
    change X 0 ω = x at h0
    rw [h0] at hh
    linarith only [hh, hTime]
  have hExpectation := (integral_congr_ae hResidual).trans hMean
  have hcInt : Integrable (fun _ : Ω => f x) P := integrable_const _
  have hfSub : Integrable (fun ω => f (X T ω) - f x) P := hfInt.sub hcInt
  rw [integral_sub hfSub hD, integral_sub hfInt hcInt, integral_const, probReal_univ, one_smul]
    at hExpectation
  have hFubini :
      (∫ ω, driftIntegral ω ∂P) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, L r.toNNReal ω ∂P := by
    simp_rw [driftIntegral, ← horizonIntegrand_integral_left L T]
    rw [← integral_prod_symm _ hH, integral_prod _ hH]
    simp_rw [horizonIntegrand_integral_right, integral_indicator measurableSet_Ioc]
  have hKernel (S : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
      (∫ y, g y ∂scalarAffineTransitionKernel D b S x) = ∫ ω, g (X S ω) ∂P := by
    rw [scalarAffineTransitionKernel_apply]
    exact integral_map ((hXa S).mono (D.filtration.le S)).aemeasurable hg.aestronglyMeasurable
  rw [hKernel T hf.continuous]
  simp_rw [hKernel _ hLc]
  linarith only [hExpectation, hFubini]

end

end ISDE.Finite
