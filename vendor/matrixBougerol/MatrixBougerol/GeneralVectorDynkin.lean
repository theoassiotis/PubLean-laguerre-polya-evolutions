module

public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.GeneralContinuousVectorIto
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Conditional expectation calculus for genuine canonical Itô integrals.
Finite expected energy is imposed on the actual transformed integrands, not
on the state or its drift. No stationarity or forward-equation uniqueness
is asserted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.GeneralVectorDynkin

/-- A finite sum of actual continuous canonical integrals with finite
expected energy has integrable values of mean zero. Independence between
the different integral processes is neither required nor asserted. -/
theorem canonical_sum_integrable_integral_zero
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ a, StronglyAdapted ℱ (K a))
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω))
    (hK : ∀ a T, MemLp (horizonIntegrand (K a) T) 2 (volume.prod P))
    (T : ℝ≥0) :
    Integrable (fun ω => ∑ a,
      continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a) T ω) P ∧
    (∫ ω, ∑ a,
      continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a) T ω ∂P) = 0 := by
  classical
  let I := fun a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a)
  have hIm a : Martingale (I a) ℱ P := continuousLocalIto_martingale_of_memLp
    (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a) (hK a)
  have hMean a : (∫ ω, I a T ω ∂P) = 0 := by
    have h := (hIm a).setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le)
      (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    exact h.symm.trans ((integral_congr_ae (continuousLocalIto_zero_time
      (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a))).trans (integral_zero Ω ℝ))
  refine ⟨integrable_finsetSum _ (fun a _ => (hIm a).integrable T), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (hIm a).integrable T)]
  simp only [hMean, Finset.sum_const_zero]

/-- A bound on the literal transformed coefficient yields its genuine
finite-horizon predictable L² input. No bound on the original diffusion
coefficient or state is needed. -/
theorem transformed_horizon_memLp
    {Ω ι α : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ι → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (σ : ι → α → ℝ≥0 → Ω → ℝ) (hσa : ∀ i a, StronglyAdapted ℱ (σ i a))
    (hσc : ∀ i a, ∀ᵐ ω ∂P, Continuous (fun t => σ i a t ω))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C : ι → α → ℝ≥0)
    (hC : ∀ i a, ∀ᵐ ω ∂P, ∀ t,
      ‖vectorPartial f i (X t ω) * σ i a t ω‖ ≤ (C i a : ℝ)) :
    ∀ i a T, MemLp (horizonIntegrand
      (fun t ω => vectorPartial f i (X t ω) * σ i a t ω) T) 2 (volume.prod P) := by
  intro i a T
  have hLa : StronglyAdapted ℱ (fun t ω => vectorPartial f i (X t ω) * σ i a t ω) :=
    fun t => ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)).mul (hσa i a t)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => vectorPartial f i (X t ω) * σ i a t ω) := by
    filter_upwards [hXc,hσc i a] with ω hx hσ
    exact ((vectorPartial_continuous f hf i).comp hx).mul hσ
  exact horizonIntegrand_memLp_two ℱ _ hLa hLc (C i a) T (hC i a)

/-- Compact support of the test function bounds its actual transformed
noise coefficients for every continuous state-dependent diffusion field.
The diffusion field itself need not be globally bounded. -/
theorem compact_transformed_coefficient_bounded
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (σ : (ι → ℝ) → ι → α → ℝ) (hσ : ∀ i u, Continuous (fun x => σ x i u))
    (i : ι) (u : α) : ∃ C : ℝ≥0, ∀ x, ‖vectorPartial f i x * σ x i u‖ ≤ (C : ℝ) := by
  have hs : HasCompactSupport (fun x => vectorPartial f i x * σ x i u) :=
    (hc.fderiv_apply ℝ (Pi.single i 1)).mul_right
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous ((vectorPartial_continuous f hf i).mul (hσ i u))
  exact ⟨⟨max C 0,le_max_right _ _⟩,fun x => (hC x).trans (le_max_left _ _)⟩

/-- The literal ordinary-time drift and Hessian correction in the spatial
finite-dimensional Itô formula. This definition asserts no identity. -/
noncomputable def itoDriftIntegral
    {Ω ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : (ι → ℝ) → ℝ) (X a : ℝ≥0 → Ω → ι → ℝ)
    (σ : ι → α → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
  (1/2 : ℝ) * (∑ i, ∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ),
    vectorSecondPartial f i j (X r.toNNReal ω) *
      ∑ u, σ i u r.toNNReal ω * σ j u r.toNNReal ω)

/-- Genuine Dynkin residual: finite expected energy of the actual
transformed coefficients implies integrability and zero expectation of the
full drift-compensated C² observable. No state, drift, or observable moment
hypothesis and no assumed zero-mean identity is supplied. -/
theorem vector_dynkin_residual
    {Ω ι α : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω-B u s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ u v, u ≠ v → ∀ s t, s ≤ t →
      IndepFun (fun ω => B u t ω-B u s ω) (fun ω => B v t ω-B v s ω) P)
    (hjoint : ∀ u v, u ≠ v → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B u t ω-B u s ω,B v t ω-B v s ω)) inferInstance) (ℱ s) P)
    (X a : ℝ≥0 → Ω → ι → ℝ) (σ : ι → α → ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hσa : ∀ i u, StronglyAdapted ℱ (σ i u))
    (hσc : ∀ i u, ∀ᵐ ω ∂P, Continuous (fun t => σ i u t ω))
    (hXI : ∀ i T, (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω =>
      ∑ u, continuousLocalIto (hB u) ℱ (hBa u) (hind u) (σ i u) (hσa i u) (hσc i u) T ω)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hL : ∀ i u T, MemLp (horizonIntegrand
      (fun t ω => vectorPartial f i (X t ω)*σ i u t ω) T) 2 (volume.prod P))
    (T : ℝ≥0) :
    Integrable (fun ω => f (X T ω)-f (X 0 ω)-itoDriftIntegral f X a σ T ω) P ∧
    (∫ ω, f (X T ω)-f (X 0 ω)-itoDriftIntegral f X a σ T ω ∂P) = 0 := by
  classical
  let L := fun i u t ω => vectorPartial f i (X t ω)*σ i u t ω
  have hLa i u : StronglyAdapted ℱ (L i u) := fun t =>
    ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)).mul (hσa i u t)
  have hLc i u : ∀ᵐ ω ∂P, Continuous (fun t => L i u t ω) := by
    filter_upwards [hXc,hσc i u] with ω hx hσ
    exact ((vectorPartial_continuous f hf i).comp hx).mul hσ
  let I := fun i u => continuousLocalIto (hB u) ℱ (hBa u) (hind u)
    (L i u) (hLa i u) (hLc i u)
  have hSpec i := canonical_sum_integrable_integral_zero B hB ℱ hBa hind
    (L i) (hLa i) (hLc i) (hL i) T
  have hSum : Integrable (fun ω => ∑ i, ∑ u, I i u T ω) P :=
    integrable_finsetSum _ (fun i _ => (hSpec i).1)
  have hMean : (∫ ω, ∑ i, ∑ u, I i u T ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hSpec i).1)]
    apply Finset.sum_eq_zero
    intro i _
    exact (hSpec i).2
  have hIto := GeneralContinuousVectorIto.continuous_vector_ito_C2_fixedTime
    B hB ℱ hBa hind hcross hjoint X a σ hXa hXc ha hσa hσc hXI f hf T
  have heq : (fun ω => f (X T ω)-f (X 0 ω)-itoDriftIntegral f X a σ T ω) =ᵐ[P]
      fun ω => ∑ i, ∑ u, I i u T ω := by
    filter_upwards [hIto] with ω h
    change f (X T ω)-f (X 0 ω) = (∑ i, ∑ u, I i u T ω) + _ + _ at h
    dsimp only [itoDriftIntegral]
    linarith only [h]
  exact ⟨hSum.congr heq.symm,(integral_congr_ae heq).trans hMean⟩

/-- An explicit deterministic bound on each actual transformed diffusion
coefficient supplies the energy hypothesis of `vector_dynkin_residual`.
The original state and diffusion may be unbounded. -/
theorem vector_dynkin_residual_of_bound
    {Ω ι α : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω-B u s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ u v, u ≠ v → ∀ s t, s ≤ t →
      IndepFun (fun ω => B u t ω-B u s ω) (fun ω => B v t ω-B v s ω) P)
    (hjoint : ∀ u v, u ≠ v → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B u t ω-B u s ω,B v t ω-B v s ω)) inferInstance) (ℱ s) P)
    (X a : ℝ≥0 → Ω → ι → ℝ) (σ : ι → α → ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hσa : ∀ i u, StronglyAdapted ℱ (σ i u))
    (hσc : ∀ i u, ∀ᵐ ω ∂P, Continuous (fun t => σ i u t ω))
    (hXI : ∀ i T, (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω =>
      ∑ u, continuousLocalIto (hB u) ℱ (hBa u) (hind u) (σ i u) (hσa i u) (hσc i u) T ω)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (C : ι → α → ℝ≥0)
    (hC : ∀ i u, ∀ᵐ ω ∂P, ∀ t,
      ‖vectorPartial f i (X t ω)*σ i u t ω‖ ≤ (C i u : ℝ))
    (T : ℝ≥0) :
    Integrable (fun ω => f (X T ω)-f (X 0 ω)-itoDriftIntegral f X a σ T ω) P ∧
    (∫ ω, f (X T ω)-f (X 0 ω)-itoDriftIntegral f X a σ T ω ∂P) = 0 := by
  exact vector_dynkin_residual B hB ℱ hBa hind hcross hjoint X a σ hXa hXc ha hσa hσc
    hXI f hf (transformed_horizon_memLp ℱ X hXa hXc σ hσa hσc f hf C hC) T

end MatrixBougerol.GeneralVectorDynkin
