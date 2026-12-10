module

public import HuaPickrell.AmbientStoppedIto
public import HuaPickrell.ScalarGaugeEulerLimit
import Mathlib.Tactic





@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace VectorEulerGaugeLimit

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def reference (D : BrownianBasis n Ω μ) (x : Fin n → ℝ)
    (t : Time) (ω : Ω) (i : Fin n) : ℝ :=
  x i + Real.sqrt 2 * (D.B i t ω - D.B i 0 ω)

omit [IsProbabilityMeasure μ] in
theorem reference_solution (D : BrownianBasis n Ω μ) (x : Fin n → ℝ) :
    IsAmbientAdditiveSolution D (fun _ _ => 0) x (reference D x) := by
  refine ⟨Eventually.of_forall (fun ω => by funext i; simp [reference]), ?_, ?_, ?_⟩
  · intro t
    change StronglyMeasurable[D.filtration t]
      (fun ω i => x i + Real.sqrt 2 * (D.B i t ω - D.B i 0 ω))
    have hXi (i : Fin n) : StronglyMeasurable[D.filtration t]
        (fun ω => x i + Real.sqrt 2 * (D.B i t ω - D.B i 0 ω)) := by
      exact stronglyMeasurable_const.add
        (((D.adapted i t).sub ((D.adapted i 0).mono (D.filtration.mono bot_le))).const_mul _)
    let : MeasurableSpace Ω := D.filtration t
    exact (Measurable.of_eval fun i => (hXi i).measurable).stronglyMeasurable
  · filter_upwards [ae_all_iff.mpr (fun i => (D.brownian i).cont)] with ω hc
    exact continuous_pi fun i => continuous_const.add (continuous_const.mul ((hc i).sub continuous_const))
  · exact Eventually.of_forall fun ω t i => by simp [reference]

/-- Drift `2∇F` against the pure Brownian reference, with exactly `m+1` uniform steps. -/
noncomputable def logLikelihood (F : (Fin n → ℝ) → ℝ) (D : BrownianBasis n Ω μ)
    (x : Fin n → ℝ) (T : Time) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ((∑ i, vectorPartial F i (reference D x (uniformItoTime T m j) ω) *
      (reference D x (uniformItoTime T m (j + 1)) ω i - reference D x (uniformItoTime T m j) ω i)) -
      ((T : ℝ) / (m + 1)) * ∑ i, vectorPartial F i (reference D x (uniformItoTime T m j) ω) ^ 2)

noncomputable def energy (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (vectorSecondPartial F i i y + vectorPartial F i y ^ 2)

noncomputable def gaugeLog (F : (Fin n → ℝ) → ℝ) (D : BrownianBasis n Ω μ)
    (x : Fin n → ℝ) (T : Time) (ω : Ω) : ℝ :=
  F (reference D x T ω) - F x -
    ∫ r in Ioc (0 : ℝ) (T : ℝ), energy F (reference D x r.toNNReal ω)

private theorem subtract_ae_limit {S W : ℕ → Ω → ℝ} {I A : Ω → ℝ}
    (hm : ∀ m, AEStronglyMeasurable (fun ω => S m ω - W m ω) μ)
    (hS : TendstoInMeasure μ S atTop I)
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun m => W m ω) atTop (𝓝 (A ω))) :
    TendstoInMeasure μ (fun m ω => S m ω - W m ω) atTop (fun ω => I ω - A ω) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (hS.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hae, hW] with ω hSω hWω
  exact hSω.sub (hWω.comp (hns.comp hms).tendsto_atTop)

private theorem exp_comp_limit {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ m, AEStronglyMeasurable (f m) μ) (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun m ω => Real.exp (f m ω)) atTop (fun ω => Real.exp (g ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun m => Real.continuous_exp.comp_aestronglyMeasurable (hm m))).mpr
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms, hms, hae.mono fun ω hω => Real.continuous_exp.continuousAt.tendsto.comp hω⟩

/-- Finite sums of the actual uniform Brownian sums converge to the sum of the
specified terminal Itô variables. -/
private theorem sum_uniform_ito_tendsto (D : BrownianBasis n Ω μ)
    (K : Fin n → Time → Ω → ℝ) (hKa : ∀ i, StronglyAdapted D.filtration (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K i t ω))
    (C : ℝ≥0) (hKb : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ‖K i t ω‖ ≤ (C : ℝ))
    (T : Time) (I : Fin n → Ω → ℝ)
    (hI : ∀ i, ∃ G : predictableL2Closure D.filtration μ,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod μ] horizonIntegrand (K i) T ∧
        I i =ᵐ[μ] itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
          (D.adapted i) (D.coordinateIncrementIndependent i) G) :
    TendstoInMeasure μ
      (fun m ω => ∑ i, simpleItoSum (D.B i) (uniformItoTime T m)
        (fun j => K i (uniformItoTime T m j)) (m + 1) ω) atTop (fun ω => ∑ i, I i ω) := by
  choose G hG hGI using hI
  let H := fun i => continuousAdaptedInput D.filtration (K i) (hKa i) (hKc i) C T (hKb i)
  have hGH (i) : G i = H i := Subtype.ext (Lp.ext ((hG i).trans
    (continuousAdaptedInput_coeFn D.filtration (K i) (hKa i) (hKc i) C T (hKb i)).symm))
  let A := fun m => ∑ i, uniformItoSumLp (D.brownian i).toIsPreBrownianReal D.filtration
    (D.coordinateIncrementIndependent i) (K i) (hKa i)
    (boundedAdapted_memLp_two D.filtration (K i) (hKa i) C (hKb i)) T m
  let Ainf := ∑ i, itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
    (D.adapted i) (D.coordinateIncrementIndependent i) (H i)
  have hconv : Tendsto A atTop (𝓝 Ainf) := tendsto_finsetSum _ fun i _ =>
    continuousAdapted_uniformItoSum_tendsto (D.brownian i).toIsPreBrownianReal D.filtration
      (D.adapted i) (D.coordinateIncrementIndependent i) (K i) (hKa i) (hKc i) C T (hKb i)
  have hleft (m) : (A m : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i, simpleItoSum (D.B i) (uniformItoTime T m)
      (fun j => K i (uniformItoTime T m j)) (m + 1) ω := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n =>
      uniformItoSumLp (D.brownian i).toIsPreBrownianReal D.filtration
        (D.coordinateIncrementIndependent i) (K i) (hKa i)
        (boundedAdapted_memLp_two D.filtration (K i) (hKa i) C (hKb i)) T m), ae_all_iff.mpr (fun i =>
      uniformItoSumLp_coeFn (D.brownian i).toIsPreBrownianReal D.filtration
        (D.coordinateIncrementIndependent i) (K i) (hKa i)
        (boundedAdapted_memLp_two D.filtration (K i) (hKa i) C (hKb i)) T m)] with ω hs hi
    rw [hs]
    exact Finset.sum_congr rfl fun i _ => hi i
  have hright : (Ainf : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i, I i ω := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n =>
      itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
        (D.adapted i) (D.coordinateIncrementIndependent i) (H i)), ae_all_iff.mpr hGI] with ω hs hi
    rw [hs]
    apply Finset.sum_congr rfl
    intro i _
    have hii := hi i
    rw [hGH i] at hii
    exact hii.symm
  exact TendstoInMeasure.congr hleft hright (tendstoInMeasure_of_tendsto_Lp hconv)

omit [IsProbabilityMeasure μ] in
theorem logLikelihood_aestronglyMeasurable (D : BrownianBasis n Ω μ) (x : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 F) (T : Time) (m : ℕ) :
    AEStronglyMeasurable (logLikelihood F D x T m) μ := by
  have hX := reference_solution D x
  have hXm (t : Time) : AEStronglyMeasurable (reference D x t) μ :=
    ((hX.adapted t).mono (D.filtration.le t)).aestronglyMeasurable
  unfold logLikelihood
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  apply AEStronglyMeasurable.sub
  · apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact ((vectorPartial_continuous F hf i).comp_aestronglyMeasurable (hXm _)).mul
      (((continuous_apply i).comp_aestronglyMeasurable (hXm _)).sub
        ((continuous_apply i).comp_aestronglyMeasurable (hXm _)))
  · exact (Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
      ((vectorPartial_continuous F hf i).comp_aestronglyMeasurable (hXm _)).pow 2)).const_mul _

/-- The genuine multivariable Euler log-likelihood converges to the Doob gauge
energy integral on the pure Brownian reference. -/
theorem logLikelihood_tendstoInMeasure (D : BrownianBasis n Ω μ) (x : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ y i, ‖vectorPartial F i y‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ y i j, ‖vectorSecondPartial F i j y‖ ≤ (C₂ : ℝ)) (T : Time) :
    TendstoInMeasure μ (logLikelihood F D x T) atTop (gaugeLog F D x T) := by
  let X := reference D x
  have hX : IsAmbientAdditiveSolution D (fun _ _ => 0) x X := reference_solution D x
  let K : Time → Ω → Fin n → ℝ := fun _ _ _ => Real.sqrt 2
  let C : Fin n → ℝ≥0 := fun _ => ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
  have hKa (i : Fin n) : StronglyAdapted D.filtration (fun t ω => K t ω i) :=
    fun _ => stronglyMeasurable_const
  have hKc (i : Fin n) : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω i) := Eventually.of_forall fun _ => continuous_const
  have hKb (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ) :=
    Eventually.of_forall fun _ _ => le_of_eq (Real.norm_of_nonneg (Real.sqrt_nonneg _))
  obtain ⟨I, hI, hformula⟩ := vector_ito_C2_bounded_continuous D.B D.brownian D.filtration
    D.adapted D.coordinateIncrementIndependent
    (fun i j hij s t _ => AmbientStoppedIto.brownian_cross_increment D i j hij s t)
    (fun i j _ s t hst => AmbientStoppedIto.brownian_joint_increment D i j s t hst)
    X (fun _ _ _ => 0) K hX.adapted hX.continuous
    (fun _ => Eventually.of_forall fun _ _ _ => intervalIntegrable_const) hKa hKc C hKb
    (AmbientStoppedIto.ambient_coordinate_terminal D (fun _ _ => 0) x X hX) F hf C₁ C₂
    (Eventually.of_forall fun ω t i => h₁ (X t ω) i)
    (Eventually.of_forall fun ω t i j => h₂ (X t ω) i j)
  let L := fun i t ω => vectorPartial F i (X t ω) * Real.sqrt 2
  have hLa (i) : StronglyAdapted D.filtration (L i) := fun t =>
    ((vectorPartial_continuous F hf i).comp_stronglyMeasurable (hX.adapted t)).mul stronglyMeasurable_const
  have hLc (i) : ∀ᵐ ω ∂μ, Continuous (fun t => L i t ω) :=
    hX.continuous.mono fun _ hc => ((vectorPartial_continuous F hf i).comp hc).mul continuous_const
  let CL : ℝ≥0 := C₁ * ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
  have hLb (i) : ∀ᵐ ω ∂μ, ∀ t, ‖L i t ω‖ ≤ (CL : ℝ) :=
    Eventually.of_forall fun ω t => by
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (h₁ (X t ω) i) (Real.sqrt_nonneg _)
  let S := fun m ω => ∑ i, simpleItoSum (D.B i) (uniformItoTime T m)
    (fun j => L i (uniformItoTime T m j)) (m + 1) ω
  have hS : TendstoInMeasure μ S atTop (fun ω => ∑ i, I i T ω) :=
    sum_uniform_ito_tendsto D L hLa hLc CL hLb T (fun i => I i T)
      (fun i => (hI i).2.2.2.2 T)
  let rate : (Fin n → ℝ) → ℝ := fun y => ∑ i, vectorPartial F i y ^ 2
  have hrate : Continuous rate := continuous_finsetSum _ fun i _ => (vectorPartial_continuous F hf i).pow 2
  let W := fun m => uniformTimeWeightSum (fun t ω => rate (X t ω)) T m
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), rate (X r.toNNReal ω)
  have hW : ∀ᵐ ω ∂μ, Tendsto (fun m => W m ω) atTop (𝓝 (A ω)) :=
    uniformTimeWeightSum_tendsto_ae _ T (hX.continuous.mono fun _ hc => hrate.comp hc)
  have heq (m : ℕ) : logLikelihood F D x T m = fun ω => S m ω - W m ω := by
    funext ω
    dsimp only [logLikelihood, S, W, simpleItoSum, uniformTimeWeightSum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [uniformItoTime_next]
    have hnoise : (∑ i, vectorPartial F i (reference D x (uniformItoTime T m j) ω) *
        (reference D x (uniformItoTime T m (j + 1)) ω i - reference D x (uniformItoTime T m j) ω i)) =
        ∑ i, L i (uniformItoTime T m j) ω *
          (D.B i (uniformItoTime T m (j + 1)) ω - D.B i (uniformItoTime T m j) ω) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [L, X, reference]
      ring
    rw [hnoise]
    dsimp only [rate, X]
    ring
  have hm (m) : AEStronglyMeasurable (logLikelihood F D x T m) μ := logLikelihood_aestronglyMeasurable D x F hf T m
  have hlimit : TendstoInMeasure μ (logLikelihood F D x T) atTop (fun ω => (∑ i, I i T ω) - A ω) := by
    have hh := subtract_ae_limit (fun m => by rw [← heq m]; exact hm m) hS hW
    exact TendstoInMeasure.congr (fun m => Eventually.of_forall fun ω => (congrFun (heq m) ω).symm) ae_eq_rfl hh
  apply TendstoInMeasure.congr (fun _ => ae_eq_rfl) _ hlimit
  filter_upwards [hformula, hX.initial, hX.continuous] with ω hi h0 hc
  have hh := hi T
  rw [h0] at hh
  have ht := AmbientStoppedIto.generator_time_integral (fun _ _ => 0)
    (fun _ => continuous_const) F hf (fun t => X t ω) hc T
  have he : AmbientStoppedIto.generator (fun _ _ => 0) F = fun y => ∑ i, vectorSecondPartial F i i y := by
    funext y
    simp [AmbientStoppedIto.generator]
  simp only [K, mul_zero, integral_zero, Finset.sum_const_zero, add_zero] at hh
  simp only [mul_zero, integral_zero, Finset.sum_const_zero, zero_add, he] at ht
  have hRint : IntegrableOn (fun r : ℝ => rate (X r.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    ((hrate.comp (hc.comp continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 T)
  have hlap : Continuous (fun y : Fin n → ℝ => ∑ i, vectorSecondPartial F i i y) :=
    continuous_finsetSum _ fun i _ => vectorSecondPartial_continuous F hf i i
  have hDint : IntegrableOn (fun r : ℝ => ∑ i, vectorSecondPartial F i i (X r.toNNReal ω))
      (Ioc (0 : ℝ) (T : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    ((hlap.comp (hc.comp continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 T)
  change (∑ i, I i T ω) - A ω = gaugeLog F D x T ω
  symm
  unfold gaugeLog energy
  simp_rw [Finset.sum_add_distrib]
  change F (X T ω) - F x -
    (∫ r in Ioc (0 : ℝ) (T : ℝ), (∑ i, vectorSecondPartial F i i (X r.toNNReal ω)) + rate (X r.toNNReal ω)) = _
  rw [integral_add hDint hRint]
  dsimp only [A, rate, X] at *
  linarith only [hh, ht]

/-- The vector Euler likelihood weights converge in probability to the
multivariable gauge exponential on the same pure reference path. -/
theorem likelihood_tendstoInMeasure (D : BrownianBasis n Ω μ) (x : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ y i, ‖vectorPartial F i y‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ y i j, ‖vectorSecondPartial F i j y‖ ≤ (C₂ : ℝ)) (T : Time) :
    TendstoInMeasure μ (fun m ω => Real.exp (logLikelihood F D x T m ω)) atTop
      (fun ω => Real.exp (gaugeLog F D x T ω)) :=
  exp_comp_limit (fun m => logLikelihood_aestronglyMeasurable D x F hf T m)
    (logLikelihood_tendstoInMeasure D x F hf C₁ C₂ h₁ h₂ T)

theorem logLikelihood_tendstoInMeasure_of_compactSupport (D : BrownianBasis n Ω μ)
    (x : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 F)
    (hs : HasCompactSupport F) (T : Time) :
    TendstoInMeasure μ (logLikelihood F D x T) atTop (gaugeLog F D x T) := by
  obtain ⟨C₁, C₂, h₁, h₂⟩ := compactSupport_vector_derivative_bounds F hf hs
  exact logLikelihood_tendstoInMeasure D x F hf C₁ C₂ h₁ h₂ T

theorem likelihood_tendstoInMeasure_of_compactSupport (D : BrownianBasis n Ω μ)
    (x : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 F)
    (hs : HasCompactSupport F) (T : Time) :
    TendstoInMeasure μ (fun m ω => Real.exp (logLikelihood F D x T m ω)) atTop
      (fun ω => Real.exp (gaugeLog F D x T ω)) := by
  obtain ⟨C₁, C₂, h₁, h₂⟩ := compactSupport_vector_derivative_bounds F hf hs
  exact likelihood_tendstoInMeasure D x F hf C₁ C₂ h₁ h₂ T

end VectorEulerGaugeLimit
end HuaPickrell
