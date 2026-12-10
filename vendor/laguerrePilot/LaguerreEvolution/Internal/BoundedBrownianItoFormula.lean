module

public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit
public import LaguerreEvolution.Internal.UniformTimeWeightSum
public import LaguerreEvolution.Internal.UniformItoSumLimit
public import LaguerreEvolution.Internal.WeightedBrownianQuadraticVariation
import Mathlib.Tactic

/-! The fixed-time scalar Brownian Itô formula for C² functions with bounded derivatives.
All stochastic/Taylor/Riemann limits are produced in the proof. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma brownian_ito_C2_bounded_fixedTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ x, ‖deriv f x‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (C₂ : ℝ)) (T : ℝ≥0) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => deriv f (B t ω)) T ∧
      (fun ω => f (B T ω) - f (B 0 ω)) =ᵐ[P] fun ω =>
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H ω +
          (1 / 2 : ℝ) * ∫ s in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (B s.toNNReal ω) := by
  let K₁ : ℝ≥0 → Ω → ℝ := fun t ω => deriv f (B t ω)
  let K₂ : ℝ≥0 → Ω → ℝ := fun t ω => iteratedDeriv 2 f (B t ω)
  have hg₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hg₂ : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have ha₁ : StronglyAdapted ℱ K₁ := fun t => hg₁.comp_stronglyMeasurable (hBa t)
  have ha₂ : StronglyAdapted ℱ K₂ := fun t => hg₂.comp_stronglyMeasurable (hBa t)
  have hc₁ : ∀ᵐ ω ∂P, Continuous (fun t => K₁ t ω) := hB.cont.mono fun _ h => hg₁.comp h
  have hc₂ : ∀ᵐ ω ∂P, Continuous (fun t => K₂ t ω) := hB.cont.mono fun _ h => hg₂.comp h
  have hb₁ : ∀ᵐ ω ∂P, ∀ t, ‖K₁ t ω‖ ≤ (C₁ : ℝ) := .of_forall fun ω t => h₁ (B t ω)
  have hb₂ : ∀ᵐ ω ∂P, ∀ t, ‖K₂ t ω‖ ≤ (C₂ : ℝ) := .of_forall fun ω t => h₂ (B t ω)
  let H := continuousAdaptedInput ℱ K₁ ha₁ hc₁ C₁ T hb₁
  let I := itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  let S : ℕ → Ω → ℝ := fun n => simpleItoSum B (uniformItoTime T n)
    (fun i => K₁ (uniformItoTime T n i)) (n + 1)
  let W : ℕ → Ω → ℝ := fun n => weightedCenteredQuadraticSum B (uniformItoTime T n)
    (fun i => K₂ (uniformItoTime T n i)) (n + 1)
  let V : ℕ → Ω → ℝ := fun n => uniformTimeWeightSum K₂ T n
  let R : ℕ → Ω → ℝ := fun n ω => secondOrderTaylorSum f
    (fun i => B (uniformItoTime T n i) ω) (n + 1)
  let D : Ω → ℝ := fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), K₂ s.toNNReal ω
  have hs : TendstoInMeasure P S atTop (fun ω => I ω) := by
    apply TendstoInMeasure.congr
      (fun n => uniformItoSumLp_coeFn hB.toIsPreBrownianReal ℱ hind K₁ ha₁
        (boundedAdapted_memLp_two ℱ K₁ ha₁ C₁ hb₁) T n) ae_eq_rfl
    exact tendstoInMeasure_of_tendsto_Lp
      (continuousAdapted_uniformItoSum_tendsto hB.toIsPreBrownianReal ℱ hBa hind K₁ ha₁ hc₁ C₁ T hb₁)
  have hw : TendstoInMeasure P W atTop (fun _ => 0) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto W (fun _ => 0)
    · intro n
      simpa only [sub_zero] using weightedCenteredQuadraticSum_memLp_two hB.toIsPreBrownianReal ℱ hind
        (uniformItoTime T n) (uniformItoTime_mono T n) (fun i => K₂ (uniformItoTime T n i))
        (fun _ => ha₂ _) (fun _ => boundedAdapted_memLp_two ℱ K₂ ha₂ C₂ hb₂ _) (n + 1)
    · simpa only [sub_zero] using brownian_uniform_weighted_quadratic_mean_square_tendsto
        hB.toIsPreBrownianReal ℱ hBa hind T (fun n i => K₂ (uniformItoTime T n i))
        (fun _ _ => ha₂ _) C₂ C₂.coe_nonneg
        (fun n i => hb₂.mono fun _ h => h (uniformItoTime T n i))
  have hr : TendstoInMeasure P R atTop (fun _ => 0) :=
    brownian_uniform_taylor_remainder_tendstoInMeasure hB ℱ hBa hind f hf T
  have hv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (nhds (D ω)) :=
    uniformTimeWeightSum_tendsto_ae K₂ T hc₂
  have heq (n : ℕ) (ω : Ω) : f (B T ω) - f (B 0 ω) =
      S n ω + (1 / 2 : ℝ) * (W n ω + V n ω) + R n ω := by
    have hwv : W n ω + V n ω = ∑ i ∈ Finset.range (n + 1),
        K₂ (uniformItoTime T n i) ω *
          (B (uniformItoTime T n (i + 1)) ω - B (uniformItoTime T n i) ω) ^ 2 := by
      have h := congrFun (weightedCenteredQuadraticSum_eq_error (B := B)
        (uniformItoTime T n) (fun i => K₂ (uniformItoTime T n i)) (n + 1)) ω
      change W n ω = _ - V n ω at h
      linarith only [h]
    have h := secondOrderTaylorSum_mesh_identity f (fun i => B (uniformItoTime T n i) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at h
    rw [hwv]
    exact h
  obtain ⟨φ, hφ, hS⟩ := hs.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hW⟩ := (hw.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hR⟩ := (hr.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨H, continuousAdaptedInput_coeFn ℱ K₁ ha₁ hc₁ C₁ T hb₁, ?_⟩
  filter_upwards [hS, hW, hR, hv] with ω hSω hWω hRω hVω
  have hs' := hSω.comp (hψ.comp hχ).tendsto_atTop
  have hw' := hWω.comp hχ.tendsto_atTop
  have hv' := hVω.comp ((hφ.comp hψ).comp hχ).tendsto_atTop
  have hl := (hs'.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ))
    atTop (nhds (1 / 2 : ℝ))).mul (hw'.add hv'))).add hRω
  have hlc : Tendsto (fun _ : ℕ => f (B T ω) - f (B 0 ω)) atTop
      (nhds (I ω + (1 / 2 : ℝ) * D ω)) := by
    have h := hl.congr' (Filter.Eventually.of_forall (fun n => (heq (φ (ψ (χ n))) ω).symm))
    simpa only [zero_add, add_zero] using h
  exact tendsto_nhds_unique tendsto_const_nhds hlc

end LaguerreGeneral.Internal
