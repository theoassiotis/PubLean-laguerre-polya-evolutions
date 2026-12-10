module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStopping
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStability

/-! Moment and initial-event adapters for actual stopped scalar restarts. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {hσc : Continuous σ} {ξ η : Ω → ℝ}

/-- For a bounded clock, the actual stopped value is square-integrable.
The bound can hold almost surely. -/
theorem RandomInitialScalarSolution.stopped_memLp_of_bounded
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) (hξ2 : MemLp ξ 2 P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hcap : ∀ᵐ ω ∂P, r ω ≤ T) :
    MemLp (fun ω => X.path (r ω) ω) 2 P := by
  obtain ⟨hXM,hX2⟩ := X.martingale_memLp_of_bounded C hσb hξ2
  obtain ⟨V,_,hV2,hV0,hV,_⟩ := InterlacingDiffusions.exists_L2_maximal_dominator ℱ X.path
    hXM hX2 (Eventually.of_forall X.continuous_path) T
  have hA := stoppedShiftIntegrand_adapted_of_progressive X.path
    (X.adapted.isStronglyProgressive_of_continuous X.continuous_path) hr
  have hm : AEStronglyMeasurable (fun ω => X.path (r ω) ω) P := by
    have he : stoppedShiftIntegrand X.path r 0 = fun ω => X.path (r ω) ω := by
      funext ω
      simp only [stoppedShiftIntegrand,add_zero]
    rw [← he]
    exact ((hA 0).mono ((stoppedShiftFiltration ℱ r hr).le 0)).aestronglyMeasurable
  refine hV2.of_le hm ?_
  filter_upwards [hV,hcap] with ω hV hcap
  rw [Real.norm_of_nonneg (hV0 ω)]
  exact hV (r ω) hcap

/-- Stopping and then restarting a bounded-noise deterministic-start scalar
solution gives an L² initial state whenever the restart clock is bounded. -/
theorem globalScalarSolution_stopped_memLp_of_bounded {x : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x)
    (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hcap : ∀ᵐ ω ∂P, r ω ≤ T) :
    MemLp (fun ω => Z.path (r ω) ω) 2 P :=
  (globalScalarSolution_toRandomInitial Z).stopped_memLp_of_bounded
    C hσb (memLp_const _) hr T hcap

/-- Initial information can select between two actual scalar solutions
on a common Brownian basis. Pathwise prefix locality gives the canonical
equation for the selected path on both branches. -/
def RandomInitialScalarSolution.piecewise
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc η)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) [DecidablePred (· ∈ A)] :
    RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc (A.piecewise ξ η) := by
  let Z := fun t => A.piecewise (X.path t) (Y.path t)
  have hZa : StronglyAdapted ℱ Z := fun t => (X.adapted t).piecewise
    (ℱ.mono (zero_le : 0 ≤ t) _ hA) (Y.adapted t)
  have hZc ω : Continuous (fun t => Z t ω) := by
    by_cases hω : ω ∈ A
    · simpa only [Z, piecewise_eq_of_mem A _ _ hω] using X.continuous_path ω
    · simpa only [Z, piecewise_eq_of_notMem A _ _ hω] using Y.continuous_path ω
  have hZ0 ω : Z 0 ω = A.piecewise ξ η ω := by
    by_cases hω : ω ∈ A
    · simp only [Z, piecewise_eq_of_mem A _ _ hω, X.initial]
    · simp only [Z, piecewise_eq_of_notMem A _ _ hω, Y.initial]
  let K := fun t ω => σ (Z t ω)
  let KX := fun t ω => σ (X.path t ω)
  let KY := fun t ω => σ (Y.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (hZa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσc.comp (hZc ω)
  have hX := continuousLocalIto_prefix_locality hB ℱ hBa hind K KX hKa
    (fun t => hσc.comp_stronglyMeasurable (X.adapted t)) hKc
    (Eventually.of_forall fun ω => hσc.comp (X.continuous_path ω))
  have hY := continuousLocalIto_prefix_locality hB ℱ hBa hind K KY hKa
    (fun t => hσc.comp_stronglyMeasurable (Y.adapted t)) hKc
    (Eventually.of_forall fun ω => hσc.comp (Y.continuous_path ω))
  refine ⟨Z,hZa,hZc,hZ0,?_⟩
  filter_upwards [X.equation,Y.equation,hX,hY] with ω hx hy hX hY t
  change Z t ω = A.piecewise ξ η ω + continuousLocalIto hB ℱ hBa hind K hKa hKc t ω
  by_cases hω : ω ∈ A
  · have hEq s (_ : s ≤ t) : K s ω = KX s ω := by
      simp only [K, KX, Z, piecewise_eq_of_mem A _ _ hω]
    rw [hX t hEq t le_rfl]
    simpa only [Z, piecewise_eq_of_mem A _ _ hω] using hx t
  · have hEq s (_ : s ≤ t) : K s ω = KY s ω := by
      simp only [K, KY, Z, piecewise_eq_of_notMem A _ _ hω]
    rw [hY t hEq t le_rfl]
    simpa only [Z, piecewise_eq_of_notMem A _ _ hω] using hy t

@[simp] theorem RandomInitialScalarSolution.piecewise_path
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc η)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) [DecidablePred (· ∈ A)] (t : ℝ≥0) :
    (X.piecewise Y hA).path t = A.piecewise (X.path t) (Y.path t) := rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
