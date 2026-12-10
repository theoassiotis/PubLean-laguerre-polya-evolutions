module

public import HuaPickrell.AdditiveCutoff
public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import LaguerreEvolution.Internal.CompactVectorCutoff
public import LaguerreEvolution.Internal.FiniteDriverItoSum
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl

/-! Actual vector Itô and stopped expectation for the ambient additive equation.
The stochastic calculus and compact-support derivative caps are imported from
the bundled LaguerreEvolution library.
All Brownian coordinates retain the receiving project's common filtration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell
namespace AmbientStoppedIto

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The additive noise has variance rate two, so its generator contains the full Laplacian. -/
noncomputable def generator (b : Fin n → (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (vectorSecondPartial f i i y + b i y * vectorPartial f i y)

theorem continuous_generator (b : Fin n → (Fin n → ℝ) → ℝ)
    (hb : ∀ i, Continuous (b i)) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (generator b f) :=
  continuous_finsetSum _ fun i _ =>
    (vectorSecondPartial_continuous f hf i i).add ((hb i).mul (vectorPartial_continuous f hf i))

omit [IsProbabilityMeasure μ] in
theorem brownian_cross_increment (D : BrownianBasis n Ω μ) (i j : Fin n) (hij : i ≠ j)
    (s t : Time) :
    IndepFun (fun ω => D.B i t ω - D.B i s ω)
      (fun ω => D.B j t ω - D.B j s ω) μ := by
  exact (D.independentPaths.indepFun hij).comp
    (φ := fun z : Time → ℝ => z t - z s) (ψ := fun z : Time → ℝ => z t - z s)
    (by fun_prop) (by fun_prop)

omit [IsProbabilityMeasure μ] in
theorem brownian_joint_increment (D : BrownianBasis n Ω μ) (i j : Fin n)
    (s t : Time) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω =>
      (D.B i t ω - D.B i s ω, D.B j t ω - D.B j s ω)) inferInstance) (D.filtration s) μ := by
  have hm : Measurable (fun z : Fin n → ℝ => (z i, z j)) := by fun_prop
  have hle : MeasurableSpace.comap (fun ω =>
      (D.B i t ω - D.B i s ω, D.B j t ω - D.B j s ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω k => D.B k t ω - D.B k s ω) inferInstance := by
    change MeasurableSpace.comap ((fun z : Fin n → ℝ => (z i, z j)) ∘
      (fun ω k => D.B k t ω - D.B k s ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  intro u v hu hv
  exact D.incrementIndependent s t hst u v (hle u hu) hv

/-- The constant `√2` coordinate integral has an explicit elementary terminal witness. -/
theorem ambient_coordinate_terminalFrom (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (x : Ω → Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolutionFrom D b x X)
    (i : Fin n) (T : Time) :
    ∃ H : predictableL2Closure D.filtration μ,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod μ]
        horizonIntegrand (fun _ _ => Real.sqrt 2) T ∧
      (fun ω => X T ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), b i (X r.toNNReal ω)) =ᵐ[μ]
        itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration (D.adapted i)
          (D.coordinateIncrementIndependent i) H := by
  let q : PredictableInterval D.filtration μ :=
    ⟨0, T, bot_le, fun _ => Real.sqrt 2, stronglyMeasurable_const, memLp_const _⟩
  refine ⟨intervalInputInClosure D.filtration μ (Finsupp.single q 1), ?_, ?_⟩
  · rw [intervalInputInClosure_val, intervalInputCombination, Finsupp.linearCombination_single,
      one_smul, predictableIntervalLp]
    exact (predictableIntervalFunction_memLp_two q).coeFn_toLp
  · have hnoise : (fun ω => Real.sqrt 2 * (D.B i T ω - D.B i 0 ω)) =ᵐ[μ]
        itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration (D.adapted i)
          (D.coordinateIncrementIndependent i)
          (intervalInputInClosure D.filtration μ (Finsupp.single q 1)) := by
      rw [itoTerminalIsometry_on_elementary, predictableIntervalIntegralLp]
      exact (predictable_brownian_step_memLp_two (D.brownian i).toIsPreBrownianReal
        D.filtration q.start q.stop q.coefficient q.measurable q.squareIntegrable
        (D.coordinateIncrementIndependent i q.start q.stop q.ordered)).coeFn_toLp.symm
    filter_upwards [hX.initial, hX.equation, hnoise] with ω hx0 he hn
    have hi0 := congrFun hx0 i
    have hi := he T i
    rw [hi0]
    linarith only [hi, hn]

theorem ambient_coordinate_terminal (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolution D b x X)
    (i : Fin n) (T : Time) :
    ∃ H : predictableL2Closure D.filtration μ,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod μ]
        horizonIntegrand (fun _ _ => Real.sqrt 2) T ∧
      (fun ω => X T ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), b i (X r.toNNReal ω)) =ᵐ[μ]
        itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration (D.adapted i)
          (D.coordinateIncrementIndependent i) H :=
  ambient_coordinate_terminalFrom D b (fun _ => x) X hX i T

theorem generator_time_integral (b : Fin n → (Fin n → ℝ) → ℝ)
    (hb : ∀ i, Continuous (b i)) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (Y : Time → Fin n → ℝ) (hY : Continuous Y) (T : Time) :
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (Y r.toNNReal) * b i (Y r.toNNReal)) +
      (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial f i i (Y r.toNNReal) * (Real.sqrt 2) ^ 2) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), generator b f (Y r.toNNReal) := by
  have hD (i : Fin n) : IntegrableOn (fun r : ℝ =>
      vectorPartial f i (Y r.toNNReal) * b i (Y r.toNNReal)) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((vectorPartial_continuous f hf i).mul (hb i)).comp
        (hY.comp continuous_real_toNNReal) |>.intervalIntegrable 0 T)
  have hQ (i : Fin n) : IntegrableOn (fun r : ℝ =>
      vectorSecondPartial f i i (Y r.toNNReal) * (Real.sqrt 2) ^ 2)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((vectorSecondPartial_continuous f hf i i).comp
        (hY.comp continuous_real_toNNReal)).mul continuous_const).intervalIntegrable 0 T)
  rw [← integral_finsetSum _ (fun i _ => hD i),
    ← integral_finsetSum _ (fun i _ => hQ i), ← integral_const_mul,
    ← integral_add (integrable_finsetSum _ (fun i _ => hD i))
      ((integrable_finsetSum _ (fun i _ => hQ i)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with r
  unfold generator
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- A genuine continuous martingale and common-time vector Itô decomposition
for every actual ambient additive solution, under explicit derivative caps. -/
theorem ambient_ito_martingaleFrom_of_bounds (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, Continuous (b i)) (x : Ω → Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolutionFrom D b x X)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ y i, ‖vectorPartial f i y‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ y i j, ‖vectorSecondPartial f i j y‖ ≤ (C₂ : ℝ)) :
    ∃ M : Time → Ω → ℝ,
      Martingale M D.filtration μ ∧ (∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) ∧
      (∀ t, MemLp (M t) 2 μ) ∧ (M 0 =ᵐ[μ] 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = f (x ω) + M t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), generator b f (X r.toNNReal ω) := by
  let A : Time → Ω → Fin n → ℝ := fun t ω i => b i (X t ω)
  let K : Time → Ω → Fin n → ℝ := fun _ _ _ => Real.sqrt 2
  have ha (i : Fin n) : ∀ᵐ ω ∂μ, ∀ s t,
      IntervalIntegrable (fun r : ℝ => A r.toNNReal ω i) volume s t :=
    hX.continuous.mono fun ω hc s t =>
      ((hb i).comp (hc.comp continuous_real_toNNReal)).intervalIntegrable s t
  have hKa (i : Fin n) : StronglyAdapted D.filtration (fun t ω => K t ω i) :=
    fun _ => stronglyMeasurable_const
  have hKc (i : Fin n) : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω i) :=
    Eventually.of_forall (fun _ => continuous_const)
  let C : Fin n → ℝ≥0 := fun _ => ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
  have hKb (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ) :=
    Eventually.of_forall fun _ _ => by exact le_of_eq (Real.norm_of_nonneg (Real.sqrt_nonneg _))
  obtain ⟨I, hI, hformula⟩ := vector_ito_C2_bounded_continuous D.B D.brownian D.filtration
    D.adapted D.coordinateIncrementIndependent
    (fun i j hij s t _ => brownian_cross_increment D i j hij s t)
    (fun i j _ s t hst => brownian_joint_increment D i j s t hst)
    X A K hX.adapted hX.continuous ha hKa hKc C hKb
    (ambient_coordinate_terminalFrom D b x X hX) f hf C₁ C₂
    (Eventually.of_forall fun ω t i => h₁ (X t ω) i)
    (Eventually.of_forall fun ω t i j => h₂ (X t ω) i j)
  let M := finiteItoDriverSum I Finset.univ
  have hM : Martingale M D.filtration μ :=
    finiteItoDriverSum_martingale D.filtration I (fun i => (hI i).2.1) _
  have hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω) :=
    finiteItoDriverSum_continuous I (fun i => (hI i).2.2.1) _
  have hdecomp : ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = f (x ω) + M t ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), generator b f (X r.toNNReal ω) := by
    filter_upwards [hformula, hX.initial, hX.continuous] with ω hω hx0 hc
    intro t
    have hi := hω t
    have ht := generator_time_integral b hb f hf (fun t => X t ω) hc t
    change f (X t ω) - f (X 0 ω) = (∑ i, I i t ω) + _ + _ at hi
    have hm : M t ω = ∑ i, I i t ω := by simp [M, finiteItoDriverSum]
    rw [hx0] at hi
    dsimp only [A, K] at hi
    linarith only [hi, ht, hm]
  have hM0 : M 0 =ᵐ[μ] 0 := by
    filter_upwards [hdecomp, hX.initial] with ω hd hx0
    have h0 := hd 0
    simp only [hx0, NNReal.coe_zero, Ioc_self, Measure.restrict_empty, integral_zero_measure] at h0
    change M 0 ω = 0
    linarith
  exact ⟨M, hM, hMc, finiteItoDriverSum_memLp_two I (fun i t => (hI i).2.2.2.1 t) _, hM0, hdecomp⟩

theorem ambient_ito_martingaleFrom (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, Continuous (b i)) (x : Ω → Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolutionFrom D b x X)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ M : Time → Ω → ℝ,
      Martingale M D.filtration μ ∧ (∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) ∧
      (∀ t, MemLp (M t) 2 μ) ∧ (M 0 =ᵐ[μ] 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = f (x ω) + M t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), generator b f (X r.toNNReal ω) := by
  obtain ⟨C₁, C₂, h₁, h₂⟩ := compactSupport_vector_derivative_bounds f hf hs
  exact ambient_ito_martingaleFrom_of_bounds D b hb x X hX f hf C₁ C₂ h₁ h₂

theorem ambient_ito_martingale_of_bounds (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, Continuous (b i)) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolution D b x X)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ y i, ‖vectorPartial f i y‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ y i j, ‖vectorSecondPartial f i j y‖ ≤ (C₂ : ℝ)) :
    ∃ M : Time → Ω → ℝ,
      Martingale M D.filtration μ ∧ (∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) ∧
      (∀ t, MemLp (M t) 2 μ) ∧ (M 0 =ᵐ[μ] 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = f x + M t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), generator b f (X r.toNNReal ω) :=
  ambient_ito_martingaleFrom_of_bounds D b hb (fun _ => x) X hX f hf C₁ C₂ h₁ h₂

theorem ambient_ito_martingale (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, Continuous (b i)) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolution D b x X)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ M : Time → Ω → ℝ,
      Martingale M D.filtration μ ∧ (∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) ∧
      (∀ t, MemLp (M t) 2 μ) ∧ (M 0 =ᵐ[μ] 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = f x + M t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), generator b f (X r.toNNReal ω) :=
  ambient_ito_martingaleFrom D b hb (fun _ => x) X hX f hf hs

/-- Optional stopping for a supplied common-time Itô decomposition. A bound on
the generator is needed only along the stopped prefix. -/
theorem stopped_expectation_le_of_decomposition_initial_bound
    (ℱ : Filtration Time ‹MeasurableSpace Ω›) (X : Time → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (R : ℝ≥0)
    (hfb : ∀ y, ‖f y‖ ≤ (R : ℝ))
    (G : (Fin n → ℝ) → ℝ) (hG : Continuous G) (a : Ω → ℝ) (A : ℝ)
    (ha : ∀ᵐ ω ∂μ, a ω ≤ A)
    (M : Time → Ω → ℝ) (hMm : Martingale M ℱ μ)
    (hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[μ] 0)
    (hdecomp : ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = a ω + M t ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), G (X r.toNNReal ω))
    (F : Time → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) (T : Time)
    (C : ℝ) (hC : 0 ≤ C)
    (hgen : ∀ᵐ ω ∂μ, ∀ t ≤ boundedClosedExitTime F T ω, G (X t ω) ≤ C) :
    Integrable (fun ω => f (X (boundedClosedExitTime F T ω) ω)) μ ∧
      (∫ ω, f (X (boundedClosedExitTime F T ω) ω) ∂μ) ≤ A + (T : ℝ) * C := by
  let ρ := boundedClosedExitTime F T
  let Z := fun ω => f (X (ρ ω) ω)
  have hZm : AEStronglyMeasurable Z μ := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable ℱ F hFa hFc n X hXa hXc T T
    have he (ω : Ω) : min T (ρ ω) = ρ ω := min_eq_right (boundedClosedExitTime_le F T ω)
    change AEStronglyMeasurable (fun ω => X (min T (ρ ω)) ω) μ at hm
    simp only [he] at hm
    exact hf.comp_aestronglyMeasurable hm
  have hZi : Integrable Z μ := (integrable_const (R : ℝ)).mono' hZm
    (Eventually.of_forall fun ω => hfb (X (ρ ω) ω))
  have hstop := continuous_martingale_closed_exit_mean ℱ F hFa hFc M hMm hMc T
  have hmean : (∫ ω, M (ρ ω) ω ∂μ) = 0 := hstop.2.2.trans
    ((integral_congr_ae hM0).trans (integral_zero Ω ℝ))
  have hupper : ∀ᵐ ω ∂μ, Z ω ≤ A + (T : ℝ) * C + M (ρ ω) ω := by
    filter_upwards [hdecomp, hXc, hgen, ha] with ω hd hc hg hstart
    have hGc : Continuous (fun r : ℝ => G (X r.toNNReal ω)) :=
      hG.comp (hc.comp continuous_real_toNNReal)
    have hGi : IntegrableOn (fun r : ℝ => G (X r.toNNReal ω))
        (Ioc (0 : ℝ) (ρ ω : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (ρ ω).coe_nonneg).mp
        (hGc.intervalIntegrable 0 (ρ ω))
    have hbound : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), G (X r.toNNReal ω)) ≤
        (ρ ω : ℝ) * C := by
      calc
        _ ≤ ∫ _r in Ioc (0 : ℝ) (ρ ω : ℝ), C := by
          apply integral_mono_ae hGi (integrable_const C)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hg r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
        _ = (ρ ω : ℝ) * C := by
          rw [← intervalIntegral.integral_of_le (ρ ω).coe_nonneg]
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have htime : (ρ ω : ℝ) ≤ T := NNReal.coe_le_coe.mpr (boundedClosedExitTime_le F T ω)
    have hTC := mul_le_mul_of_nonneg_right htime hC
    have he := hd (ρ ω)
    change Z ω = a ω + M (ρ ω) ω + _ at he
    linarith only [he, hbound, hTC, hstart]
  have hmeanle := integral_mono_ae hZi ((integrable_const (A + (T : ℝ) * C)).add hstop.1) hupper
  change (∫ ω, Z ω ∂μ) ≤ ∫ ω, (A + (T : ℝ) * C) + M (ρ ω) ω ∂μ at hmeanle
  rw [integral_add (integrable_const _) hstop.1, hmean] at hmeanle
  simp only [integral_const, probReal_univ, one_smul, add_zero] at hmeanle
  exact ⟨hZi, hmeanle⟩

theorem stopped_expectation_le_of_decomposition
    (ℱ : Filtration Time ‹MeasurableSpace Ω›) (X : Time → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (R : ℝ≥0)
    (hfb : ∀ y, ‖f y‖ ≤ (R : ℝ))
    (G : (Fin n → ℝ) → ℝ) (hG : Continuous G) (a : ℝ)
    (M : Time → Ω → ℝ) (hMm : Martingale M ℱ μ)
    (hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[μ] 0)
    (hdecomp : ∀ᵐ ω ∂μ, ∀ t, f (X t ω) = a + M t ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), G (X r.toNNReal ω))
    (F : Time → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) (T : Time)
    (C : ℝ) (hC : 0 ≤ C)
    (hgen : ∀ᵐ ω ∂μ, ∀ t ≤ boundedClosedExitTime F T ω, G (X t ω) ≤ C) :
    Integrable (fun ω => f (X (boundedClosedExitTime F T ω) ω)) μ ∧
      (∫ ω, f (X (boundedClosedExitTime F T ω) ω) ∂μ) ≤ a + (T : ℝ) * C :=
  stopped_expectation_le_of_decomposition_initial_bound ℱ X hXa hXc f hf R hfb G hG
    (fun _ => a) a (Eventually.of_forall fun _ => le_rfl) M hMm hMc hM0 hdecomp
    F hFa hFc T C hC hgen

/-- Stopped expectation bound for an actual ambient additive solution and a C²
compactly supported test, with the generator controlled only up to the sensor exit. -/
theorem ambient_stopped_expectation_le_of_initial_bound (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, Continuous (b i)) (x : Ω → Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolutionFrom D b x X)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (A : ℝ) (hstart : ∀ᵐ ω ∂μ, f (x ω) ≤ A)
    (F : Time → Ω → ℝ) (hFa : StronglyAdapted D.filtration F)
    (hFc : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) (T : Time)
    (C : ℝ) (hC : 0 ≤ C)
    (hgen : ∀ᵐ ω ∂μ, ∀ t ≤ boundedClosedExitTime F T ω, generator b f (X t ω) ≤ C) :
    Integrable (fun ω => f (X (boundedClosedExitTime F T ω) ω)) μ ∧
      (∫ ω, f (X (boundedClosedExitTime F T ω) ω) ∂μ) ≤ A + (T : ℝ) * C := by
  obtain ⟨M, hMm, hMc, _, hM0, hdecomp⟩ := ambient_ito_martingaleFrom D b hb x X hX f hf hs
  obtain ⟨R, hR⟩ := compactSupport_continuous_bound f hf.continuous hs
  exact stopped_expectation_le_of_decomposition_initial_bound D.filtration X hX.adapted hX.continuous
    f hf.continuous R hR (generator b f) (continuous_generator b hb f hf) (fun ω => f (x ω)) A hstart
    M hMm hMc hM0 hdecomp F hFa hFc T C hC hgen

theorem ambient_stopped_expectation_le (D : BrownianBasis n Ω μ)
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, Continuous (b i)) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) (hX : IsAmbientAdditiveSolution D b x X)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (F : Time → Ω → ℝ) (hFa : StronglyAdapted D.filtration F)
    (hFc : ∀ᵐ ω ∂μ, Continuous (fun t => F t ω)) (T : Time)
    (C : ℝ) (hC : 0 ≤ C)
    (hgen : ∀ᵐ ω ∂μ, ∀ t ≤ boundedClosedExitTime F T ω, generator b f (X t ω) ≤ C) :
    Integrable (fun ω => f (X (boundedClosedExitTime F T ω) ω)) μ ∧
      (∫ ω, f (X (boundedClosedExitTime F T ω) ω) ∂μ) ≤ f x + (T : ℝ) * C := by
  obtain ⟨M, hMm, hMc, _, hM0, hdecomp⟩ := ambient_ito_martingale D b hb x X hX f hf hs
  obtain ⟨R, hR⟩ := compactSupport_continuous_bound f hf.continuous hs
  exact stopped_expectation_le_of_decomposition D.filtration X hX.adapted hX.continuous
    f hf.continuous R hR (generator b f) (continuous_generator b hb f hf) (f x)
    M hMm hMc hM0 hdecomp F hFa hFc T C hC hgen

end AmbientStoppedIto
end HuaPickrell
