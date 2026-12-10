module

public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Stochastic.TimeDependentItoFiniteVariation
import Mathlib.Tactic

/-! Actual compact-prefix localization of canonical spatial test integrals.
The deterministic derivative bounds are derived on a genuine compact ball in
physical-time/spatial state space. No derivative cap or desired stopped mean
is an assumption. The actual clipped-canonical local integral interface and
stopping means use the bundled LaguerreEvolution definitions
via StoppedCanonicalLocalIto. Empty spatial coordinate types are allowed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual continuous spatial partials have deterministic bounds on the
compact augmented norm ball; the bounds are constructed, not assumed. -/
private theorem compact_timeSpace_partial_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (T R : ℝ≥0) :
    ∃ D : ι → ℝ≥0, ∀ i z, ‖z‖ ≤ (T : ℝ) + (R : ℝ) + 1 →
      ‖vectorPartial F (Sum.inr i) z‖ ≤ (D i : ℝ) := by
  have hb (i : ι) := (isCompact_closedBall (0 : (Unit ⊕ ι) → ℝ)
    ((T : ℝ) + (R : ℝ) + 1)).exists_bound_of_continuousOn
      (vectorPartial_continuous F hF (Sum.inr i)).continuousOn
  choose D hD using hb
  refine ⟨fun i => ⟨max (D i) 0, le_max_right _ _⟩, ?_⟩
  intro i z hz
  exact (hD i z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).trans
    (le_max_left _ _)

private theorem timeSpaceState_norm_le_on_prefix {Ω ι : Type*} [Fintype ι]
    (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) (s T R : ℝ≥0)
    (hs : s ≤ T) (hX : ‖X s ω‖ ≤ (R : ℝ)) :
    ‖timeSpaceState X s ω‖ ≤ (T : ℝ) + (R : ℝ) + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  cases j with
  | inl u =>
    change ‖(s : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg s.coe_nonneg]
    have hs' : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs
    linarith only [hs', R.coe_nonneg]
  | inr i =>
    change ‖X s ω i‖ ≤ _
    have hx := (norm_le_pi_norm (X s ω) i).trans hX
    linarith only [hx, T.coe_nonneg]

/-- Compact state and coefficient bounds give actual derivative-weighted
integrand bounds on the random prefix, including its endpoint. -/
private theorem exists_compact_spatial_weight_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    (X K : ℝ≥0 → Ω → ι → ℝ) (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (R : ℝ≥0) (C : ι → ℝ≥0)
    (hXbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖X s ω‖ ≤ (R : ℝ))
    (hKbound : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω i‖ ≤ (C i : ℝ)) :
    ∃ D : ι → ℝ≥0, ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω,
      ‖vectorPartial F (Sum.inr i) (timeSpaceState X s ω) * K s ω i‖ ≤ (D i : ℝ) := by
  obtain ⟨D, hD⟩ := compact_timeSpace_partial_bounds F hF T R
  refine ⟨fun i => D i * C i, ?_⟩
  intro i
  filter_upwards [hXbound, hKbound i] with ω hXω hKω
  intro s hs
  have hgrad := hD i (timeSpaceState X s ω)
    (timeSpaceState_norm_le_on_prefix X ω s T R (hs.trans (hT ω)) (hXω s hs))
  simpa only [norm_mul, NNReal.coe_mul] using
    mul_le_mul hgrad (hKω s hs) (norm_nonneg _) (D i).coe_nonneg

set_option backward.isDefEq.respectTransparency false in
/-- Actual sums of canonical spatial test integrals have zero bounded-stopping
mean under compact state and coefficient bounds. All derivative bounds are
proved from the global C² test on an actual compact augmented ball. -/
theorem compactCanonicalIto_bounded_stopping_sum_mean {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (J : ι → ℝ≥0 → Ω → ℝ)
    (hJspec : ∀ i, StronglyAdapted ℱ (J i) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => J i t ω)) ∧
      ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
        (∀ n, StronglyAdapted ℱ (G n) ∧ Martingale (G n) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => G n t ω)) ∧ (∀ t, MemLp (G n t) 2 P) ∧
            ∀ S, ∃ H : predictableL2Closure ℱ P,
              (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                horizonIntegrand (fun t ω => realAmplitudeClip n
                  (vectorPartial F (Sum.inr i) (timeSpaceState X t ω) * K t ω i)) S ∧
                  G n S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ∀ᵐ ω ∂P, ∀ S (n : ℕ),
          (∀ s ≤ S, ‖vectorPartial F (Sum.inr i) (timeSpaceState X s ω) * K s ω i‖ ≤ (n : ℝ)) →
            ∀ t ≤ S, J i t ω = G n t ω)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (R : ℝ≥0) (C : ι → ℝ≥0)
    (hXbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖X s ω‖ ≤ (R : ℝ))
    (hKbound : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω i‖ ≤ (C i : ℝ)) :
    Integrable (fun ω => ∑ i, J i (ρ ω) ω) P ∧
      (∫ ω, ∑ i, J i (ρ ω) ω ∂P) = 0 := by
  let L : ι → ℝ≥0 → Ω → ℝ :=
    fun i s ω => vectorPartial F (Sum.inr i) (timeSpaceState X s ω) * K s ω i
  have hLa (i) : StronglyAdapted ℱ (L i) := fun s =>
    ((vectorPartial_continuous F hF (Sum.inr i)).comp_stronglyMeasurable
      (timeSpaceState_stronglyAdapted ℱ X hXa s)).mul (hKa i s)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun s => L i s ω) := by
    filter_upwards [hXc, hKc i] with ω hXω hKω
    exact ((vectorPartial_continuous F hF (Sum.inr i)).comp
      (timeSpaceState_continuous X ω hXω)).mul hKω
  obtain ⟨D, hD⟩ := exists_compact_spatial_weight_bounds X K F hF ρ T hT R C hXbound hKbound
  have hmean (i) := canonicalLocalItoSpec_bounded_stopping_mean
    (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) (J i) (hJspec i)
    ρ hρ T hT (D i) (hD i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (hmean i).1), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => (hmean i).1)]
  exact Finset.sum_eq_zero fun i _ => (hmean i).2

set_option backward.isDefEq.respectTransparency false in
/-- The same actual compact-localized zero-mean identity at a raw closed-exit
prefix, with no stopping-time hypothesis on the raw closed-exit clock. -/
theorem compactCanonicalIto_closed_exit_prefix_sum_mean {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (J : ι → ℝ≥0 → Ω → ℝ)
    (hJspec : ∀ i, StronglyAdapted ℱ (J i) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => J i t ω)) ∧
      ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
        (∀ n, StronglyAdapted ℱ (G n) ∧ Martingale (G n) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => G n t ω)) ∧ (∀ t, MemLp (G n t) 2 P) ∧
            ∀ S, ∃ H : predictableL2Closure ℱ P,
              (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                horizonIntegrand (fun t ω => realAmplitudeClip n
                  (vectorPartial F (Sum.inr i) (timeSpaceState X t ω) * K t ω i)) S ∧
                  G n S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ∀ᵐ ω ∂P, ∀ S (n : ℕ),
          (∀ s ≤ S, ‖vectorPartial F (Sum.inr i) (timeSpaceState X s ω) * K s ω i‖ ≤ (n : ℝ)) →
            ∀ t ≤ S, J i t ω = G n t ω)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (R : ℝ≥0) (C : ι → ℝ≥0)
    (hXbound : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ‖X s ω‖ ≤ (R : ℝ))
    (hKbound : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ‖K s ω i‖ ≤ (C i : ℝ)) :
    Integrable (fun ω => ∑ i, J i (min t (boundedClosedExitTime q T ω)) ω) P ∧
      (∫ ω, ∑ i, J i (min t (boundedClosedExitTime q T ω)) ω ∂P) = 0 := by
  let L : ι → ℝ≥0 → Ω → ℝ :=
    fun i s ω => vectorPartial F (Sum.inr i) (timeSpaceState X s ω) * K s ω i
  have hLa (i) : StronglyAdapted ℱ (L i) := fun s =>
    ((vectorPartial_continuous F hF (Sum.inr i)).comp_stronglyMeasurable
      (timeSpaceState_stronglyAdapted ℱ X hXa s)).mul (hKa i s)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun s => L i s ω) := by
    filter_upwards [hXc, hKc i] with ω hXω hKω
    exact ((vectorPartial_continuous F hF (Sum.inr i)).comp
      (timeSpaceState_continuous X ω hXω)).mul hKω
  let ρ := fun ω => min t (boundedClosedExitTime q T ω)
  have hT : ∀ ω, ρ ω ≤ T := fun _ => (min_le_left _ _).trans ht
  obtain ⟨D, hD⟩ := exists_compact_spatial_weight_bounds X K F hF ρ T hT R C hXbound hKbound
  have hmean (i) := canonicalLocalItoSpec_closed_exit_prefix_mean
    (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) (J i) (hJspec i)
    q hqa hqc T t ht (D i) (hD i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (hmean i).1), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => (hmean i).1)]
  exact Finset.sum_eq_zero fun i _ => (hmean i).2

end InterlacingDiffusions.Stochastic
