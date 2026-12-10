module

public import LaguerreEvolution.Internal.BoundedVectorItoFormula
public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariation
import Mathlib.Tactic

/-! Actual finite-dimensional diagonal Itô formula with continuous signed
Stieltjes regulators. Brownian integral, cross-variation, vector Taylor and
assembly use bundled LaguerreEvolution.Internal.BoundedVectorItoFormula and its imported helper modules.
The new finite-variation edges use actual Stieltjes mesh convergence and
zero quadratic variation from ScalarItoFiniteVariation. 
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
/-- The actual state weighted sums converge to canonical Brownian, Lebesgue
and signed Stieltjes integrals. -/
lemma bounded_ito_fv_process_weighted_sum_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a L K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hLa : StronglyAdapted ℱ L) (hKa : StronglyAdapted ℱ K)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (CL CK T : ℝ≥0)
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (CL : ℝ))
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (CK : ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω))
    (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) - (kL ω S - kU ω S)) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => L t ω * K t ω) T ∧
        TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
          (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) atTop
          (fun ω => itoTerminalIsometry hB ℱ hBa hind H ω +
            (∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal ω * a r.toNNReal ω) +
            ((∫ t in Icc (0 : ℝ≥0) T, L t ω ∂(kL ω).measure) -
              (∫ t in Icc (0 : ℝ≥0) T, L t ω ∂(kU ω).measure))) := by
  let A := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t + (kL ω t - kU ω t)
  let M := fun t ω => X t ω - X 0 ω - A t ω
  have hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H := by
    intro S
    obtain ⟨H, hH, hM⟩ := hXI S
    refine ⟨H, hH, ?_⟩
    simpa only [M, A, timeIntegralPrimitive, sub_add_eq_sub_sub] using hM
  obtain ⟨H, hH, hS⟩ := weightedItoSum_tendstoInMeasure hB ℱ hBa hind L K hLa hKa hLc hKc
    CL CK T hLb hKb M hMI
  refine ⟨H, hH, ?_⟩
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
      (A (uniformItoTime T n (k + 1)) ω - A (uniformItoTime T n k) ω)) atTop
        (nhds ((∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal ω * a r.toNNReal ω) +
          ((∫ t in Icc (0 : ℝ≥0) T, L t ω ∂(kL ω).measure) -
            (∫ t in Icc (0 : ℝ≥0) T, L t ω ∂(kU ω).measure)))) := by
    filter_upwards [ha, hLc, hkL, hkU] with ω haω hLω hkLω hkUω
    have hd := timeIntegralPrimitive_weightedSum_tendsto _ haω _ hLω T
    have hr := stieltjesNet_uniformIto_weightedSum_tendsto
      (kL ω) (kU ω) hkLω hkUω (fun t => L t ω) T hLω.continuousOn
    convert hd.add hr using 1
    ext n
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [A]
    ring
  have hXm (t : ℝ≥0) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hLm (t : ℝ≥0) : StronglyMeasurable (L t) := (hLa t).mono (ℱ.le t)
  have hFm (n : ℕ) : StronglyMeasurable (fun ω => ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
      (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (hLm _).mul ((hXm _).sub (hXm _))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hFm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hSa⟩ := (hS.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hSa, hV] with ω hSω hVω
  have hsum := hSω.add (hVω.comp (hns.comp hφ).tendsto_atTop)
  have heq (n) : (∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
      (M (uniformItoTime T n (k + 1)) ω - M (uniformItoTime T n k) ω)) +
      (∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
        (A (uniformItoTime T n (k + 1)) ω - A (uniformItoTime T n k) ω)) =
      ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [M]
    ring
  simpa only [Function.comp_def, heq, add_assoc] using hsum

set_option backward.isDefEq.respectTransparency false in
/-- Actual state quadratic variation is unchanged by the continuous signed
Stieltjes finite-variation part. -/
lemma bounded_ito_fv_process_quadratic_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω))
    (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) - (kL ω S - kU ω S)) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (T : ℝ≥0) :
    TendstoInMeasure P (fun n => brownianQuadraticSum X (uniformItoTime T n) (n + 1)) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω ^ 2) := by
  let A := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t + (kL ω t - kU ω t)
  let M := fun t ω => X t ω - X 0 ω - A t ω
  have hMI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    intro S
    obtain ⟨H, hH, hM⟩ := hXI S
    refine ⟨H, hH, ?_⟩
    simpa only [M, A, timeIntegralPrimitive, sub_add_eq_sub_sub] using hM
  have hQ := bounded_ito_quadratic_variation_of_terminal hB ℱ hBa hind K hKa hKc C hKb M hMI T
  have hQA : ∀ᵐ ω ∂P, Tendsto (fun n =>
      brownianQuadraticSum A (uniformItoTime T n) (n + 1) ω) atTop (nhds 0) :=
    by
      filter_upwards [ha, hkL, hkU] with ω haω hkLω hkUω
      exact timePrimitive_add_stieltjesNet_uniformIto_square_tendsto
        (fun r : ℝ => a r.toNNReal ω) haω (kL ω) (kU ω) hkLω hkUω T
  have hXm (t) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hQm (n : ℕ) : StronglyMeasurable
      (fun ω => brownianQuadraticSum X (uniformItoTime T n) (n + 1) ω) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    exact ((hXm _).sub (hXm _)).pow 2
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hQm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hQa⟩ := (hQ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hQa, hQA] with ω hQω hAω
  let da := fun n i => A (uniformItoTime T (ns (φ n)) (i + 1)) ω -
    A (uniformItoTime T (ns (φ n)) i) ω
  let dm := fun n i => M (uniformItoTime T (ns (φ n)) (i + 1)) ω -
    M (uniformItoTime T (ns (φ n)) i) ω
  have hdx (n i) : X (uniformItoTime T (ns (φ n)) (i + 1)) ω -
      X (uniformItoTime T (ns (φ n)) i) ω = da n i + dm n i := by
    dsimp only [da, dm, M]
    ring
  have h := quadratic_perturbation_tendsto da dm (fun n => ns (φ n) + 1)
    (hAω.comp (hns.comp hφ).tendsto_atTop) _ hQω
  simpa only [brownianQuadraticSum, hdx] using h

set_option backward.isDefEq.respectTransparency false in
/-- Vector Taylor remainders vanish using the proved coordinate quadratic
limits; no state mesh-limit hypothesis is required. -/
private lemma bounded_vector_ito_fv_taylor_remainder_tendsto {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ω => vectorTaylorSum f
      (fun k => X (uniformItoTime T n k) ω) (n + 1)) atTop (fun _ => 0) := by
  classical
  have hXm (t) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let Q := fun i n ω => brownianQuadraticSum (fun t ω => X t ω i)
    (uniformItoTime T n) (n + 1) ω
  let Z := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2
  have hQi (i) : TendstoInMeasure P (Q i) atTop (Z i) :=
    bounded_ito_fv_process_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
      (fun t ω => X t ω i) (fun t ω => a t ω i) (fun t ω => K t ω i)
      (hXi i) (ha i) (hKa i) (hKc i) (C i) (hKb i) (kL i) (kU i) (hkL i) (hkU i) (hXI i) T
  have hQm (i n) : AEStronglyMeasurable (Q i n) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (((continuous_apply i).comp_stronglyMeasurable (hXm _)).sub
      ((continuous_apply i).comp_stronglyMeasurable (hXm _))).pow 2
  have hQ := finite_sum_tendstoInMeasure Finset.univ Q Z (fun i _ n => hQm i n) (fun i _ => hQi i)
  apply vector_taylor_remainder_tendstoInMeasure X hXm hXc f hf T (fun ω => ∑ i, Z i ω)
  have he : (fun n ω => ∑ i, Q i n ω) = (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) := by
    funext n ω
    exact Finset.sum_comm
  rw [he] at hQ
  exact hQ


set_option backward.isDefEq.respectTransparency false in
/-- Fixed-time actual vector Itô formula for diagonal independent Brownian
drivers and continuous signed Stieltjes regulators. In particular, no absolute
continuity of the regulators is assumed. The given state and its canonical
Brownian residual are inputs; this does not construct a reflected SDE. -/
theorem vector_ito_C2_bounded_finiteVariation_fixedTime {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ)) (T : ℝ≥0) :
    ∃ H : ι → predictableL2Closure ℱ P,
      (∀ i, ((H i).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => vectorPartial f i (X t ω) * K t ω i) T) ∧
      (fun ω => f (X T ω) - f (X 0 ω)) =ᵐ[P] fun ω =>
        (∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i) ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, vectorPartial f i (X t ω) ∂(kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, vectorPartial f i (X t ω) ∂(kU i ω).measure))) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i i (X r.toNNReal ω) * K r.toNNReal ω i ^ 2) := by
  classical
  let A : ι → ℝ≥0 → Ω → ℝ := fun i t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω i) t + (kL i ω t - kU i ω t)
  let M : ι → ℝ≥0 → Ω → ℝ := fun i t ω => X t ω i - X 0 ω i - A i t ω
  have hMI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        M i S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    intro i S
    obtain ⟨H, hH, hM⟩ := hXI i S
    refine ⟨H, hH, ?_⟩
    simpa only [M, A, timeIntegralPrimitive, sub_add_eq_sub_sub] using hM
  let L : ι → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial f i (X t ω)
  let W : ι → ι → ℝ≥0 → Ω → ℝ := fun i j t ω => vectorSecondPartial f i j (X t ω)
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t => (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hWa (i j) : StronglyAdapted ℱ (W i j) := fun t => (vectorSecondPartial_continuous f hf i j).comp_stronglyMeasurable (hXa t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := hXc.mono fun _ hc => (vectorPartial_continuous f hf i).comp hc
  have hWc (i j) : ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω) := hXc.mono fun _ hc => (vectorSecondPartial_continuous f hf i j).comp hc
  have hLb (i) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ (C₁ : ℝ) := h₁.mono fun _ hb t => hb t i
  have hWb (i j) : ∀ᵐ ω ∂P, ∀ t, ‖W i j t ω‖ ≤ (C₂ : ℝ) := h₂.mono fun _ hb t => hb t i j
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let S : ι → ℕ → Ω → ℝ := fun i n ω => ∑ k ∈ Finset.range (n + 1), L i (uniformItoTime T n k) ω *
    (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i)
  have hSi (i) := bounded_ito_fv_process_weighted_sum_tendsto (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => X t ω i) (fun t ω => a t ω i) (L i) (fun t ω => K t ω i)
    (hXi i) (ha i) (hLa i) (hKa i) (hLc i) (hKc i) C₁ (C i) T (hLb i) (hKb i) (kL i) (kU i) (hkL i) (hkU i) (hXI i)
  choose H hH hS using hSi
  let I := fun i => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i)
  let D := fun i ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), L i r.toNNReal ω * a r.toNNReal ω i) +
    ((∫ t in Icc (0 : ℝ≥0) T, L i t ω ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, L i t ω ∂(kU i ω).measure))
  let Z := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), W i i r.toNNReal ω * K r.toNNReal ω i ^ 2
  have hXm (i t) : StronglyMeasurable (fun ω => X t ω i) := (hXi i t).mono (ℱ.le t)
  have hSm (i n) : StronglyMeasurable (S i n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hLa i _).mono (ℱ.le _)).mul ((hXm i _).sub (hXm i _))
  have hST := finite_sum_tendstoInMeasure Finset.univ S (fun i ω => I i ω + D i ω)
    (fun i _ n => (hSm i n).aestronglyMeasurable) (fun i _ => by simpa only [D, I, add_assoc] using hS i)
  let da : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => A i (uniformItoTime T n (k + 1)) ω - A i (uniformItoTime T n k) ω
  let dm : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => M i (uniformItoTime T n (k + 1)) ω - M i (uniformItoTime T n k) ω
  have hinc (i n k ω) : da i n k ω + dm i n k ω =
      X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i := by
    dsimp only [da, dm, M]
    ring
  let V := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2
  have hQM (i) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), dm i n k ω ^ 2) atTop (V i) :=
    bounded_ito_quadratic_variation_of_terminal (hB i) ℱ (hBa i) (hind i)
      (fun t ω => K t ω i) (hKa i) (hKc i) (C i) (hKb i) (M i) (hMI i) T
  have hQA (i) : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), da i n k ω ^ 2) atTop (nhds 0) :=
    by
      filter_upwards [ha i, hkL i, hkU i] with ω haω hkLω hkUω
      exact timePrimitive_add_stieltjesNet_uniformIto_square_tendsto
        (fun r : ℝ => a r.toNNReal ω i) haω (kL i ω) (kU i ω) hkLω hkUω T
  let Q : ι → ι → ℕ → Ω → ℝ := fun i j n ω => ∑ k ∈ Finset.range (n + 1), W i j (uniformItoTime T n k) ω *
    ((X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
      (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j))
  have hQm (i j n) : StronglyMeasurable (Q i j n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hWa i j _).mono (ℱ.le _)).mul (((hXm i _).sub (hXm i _)).mul ((hXm j _).sub (hXm j _)))
  have hQref (i j) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1),
      W i j (uniformItoTime T n k) ω * (dm i n k ω * dm j n k ω)) atTop (fun ω => if j = i then Z i ω else 0) := by
    by_cases heq : j = i
    · subst j
      simpa only [ite_true, Z, dm, pow_two] using bounded_ito_weighted_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
        (W i i) (fun t ω => K t ω i) (hWa i i) (hKa i) (hWc i i) (hKc i) C₂ (C i) T
        (hWb i i) (hKb i) (M i) (hMI i)
    · simpa only [heq, ite_false] using (bounded_ito_weighted_cross_limits (hB i) (hB j) ℱ (hBa i) (hBa j)
        (hind i) (hind j) (hcross i j (Ne.symm heq)) (hjoint i j (Ne.symm heq))
        (fun t ω => K t ω i) (fun t ω => K t ω j) (hKa i) (hKa j) (hKc i) (hKc j)
        (C i) (C j) (hKb i) (hKb j) (M i) (M j) (hMI i) (hMI j) T
        (fun n k => W i j (uniformItoTime T n k)) (fun _ _ => hWa i j _) C₂
        (fun _ _ => (hWb i j).mono fun _ hb => hb _)).2
  have hQij (i j) : TendstoInMeasure P (Q i j) atTop (fun ω => if j = i then Z i ω else 0) := by
    have ht := weighted_bilinear_perturbation_inMeasure (da i) (da j) (dm i) (dm j)
      (fun n k => W i j (uniformItoTime T n k)) (fun n => n + 1) C₂
      ((hWb i j).mono fun ω hb n k _ => by simpa only [Real.norm_eq_abs] using hb (uniformItoTime T n k))
      (hQA i) (hQA j) (V i) (V j) (fun ω => if j = i then Z i ω else 0) (hQM i) (hQM j) (hQref i j)
      (fun n => by simpa only [hinc] using (hQm i j n).aestronglyMeasurable)
    simpa only [hinc] using ht
  let QR := fun i n ω => ∑ j, Q i j n ω
  have hQRm (i n) : StronglyMeasurable (QR i n) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ => hQm i j n)
  have hQR (i) : TendstoInMeasure P (QR i) atTop (Z i) := by
    have h := finite_sum_tendstoInMeasure Finset.univ (Q i) (fun j ω => if j = i then Z i ω else 0)
      (fun j _ n => (hQm i j n).aestronglyMeasurable) (fun j _ => hQij i j)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hQT := finite_sum_tendstoInMeasure Finset.univ QR Z
    (fun i _ n => (hQRm i n).aestronglyMeasurable) (fun i _ => hQR i)
  have hRT := bounded_vector_ito_fv_taylor_remainder_tendsto B hB ℱ hBa hind X a K hXa hXc ha
    hKa hKc C hKb kL kU hkL hkU hXI f hf T
  obtain ⟨φ, hφ, hSa⟩ := hST.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQT.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hRemAE⟩ := (hRT.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let ns := (φ ∘ ψ) ∘ χ
  refine ⟨H, hH, ?_⟩
  filter_upwards [hSa, hQa, hRemAE] with ω hSω hQω hRω
  have hS' := hSω.comp (hψ.comp hχ).tendsto_atTop
  have hQ' := hQω.comp hχ.tendsto_atTop
  have heq (n) : f (X T ω) - f (X 0 ω) = (∑ i, S i n ω) +
      (1 / 2 : ℝ) * (∑ i, QR i n ω) + vectorTaylorSum f (fun k => X (uniformItoTime T n k) ω) (n + 1) := by
    have ht := finite_vector_taylor_mesh_identity f (fun k => X (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at ht
    have hs : (∑ k ∈ Finset.range (n + 1), ∑ i,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          fderiv ℝ f (X (uniformItoTime T n k) ω) (Pi.single i 1)) = ∑ i, S i n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [S, L, vectorPartial]
      ring
    have hq : (∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j) *
            fderiv ℝ (fderiv ℝ f) (X (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1)) =
        ∑ i, QR i n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [Q, W, vectorSecondPartial]
      ring
    rw [hs, hq] at ht
    exact ht
  have hlim := (hS'.add (hQ'.const_mul (1 / 2 : ℝ))).add hRω
  have hc : Tendsto (fun _ : ℕ => f (X T ω) - f (X 0 ω)) atTop
      (nhds ((∑ i, I i ω) + (∑ i, D i ω) + (1 / 2 : ℝ) * ∑ i, Z i ω)) := by
    have h := hlim.congr' (Filter.Eventually.of_forall fun n => (heq (ns n)).symm)
    simpa only [add_zero, Finset.sum_add_distrib] using h
  simpa only [I, D, Z, L, W, Finset.sum_add_distrib, add_assoc] using
    (tendsto_nhds_unique tendsto_const_nhds hc)

end InterlacingDiffusions.Stochastic
