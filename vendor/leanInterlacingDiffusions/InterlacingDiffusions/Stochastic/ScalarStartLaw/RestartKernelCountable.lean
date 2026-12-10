module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelUniqueness
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftRandomInitial

/-! Canonical scalar Itô equations can be glued along a countable partition
measurable at time zero. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω J : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {hσc : Continuous σ} {a : J → ℝ} {i : Ω → J}
  (hi : Measurable[ℱ 0] i)
  (Z : ∀ j, GlobalScalarSolution P B hB ℱ hBa hind σ hσc (a j))

include hi

/-- Selecting a trajectory by a countable time-zero index preserves strong
adaptation. -/
theorem scalar_countable_start_adapted :
    StronglyAdapted ℱ (fun t ω => (Z (i ω)).path t ω) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact ((measurable_from_prod_countable_right
    (f := fun q : J × Ω => (Z q.1).path t q.2)
    (fun j => ((Z j).adapted t).measurable)).comp
    ((hi.mono (ℱ.mono bot_le) le_rfl).prodMk measurable_id)).stronglyMeasurable

/-- The selected continuous path solves the actual canonical equation with the
selected initial value. The exceptional event is simultaneous in time. -/
theorem scalar_countable_start_equation :
    ∀ᵐ ω ∂P, ∀ t, (Z (i ω)).path t ω = a (i ω) +
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ ((Z (i ω)).path s ω))
        (fun s => hσc.comp_stronglyMeasurable (scalar_countable_start_adapted hi Z s))
        (Eventually.of_forall fun ω => hσc.comp ((Z (i ω)).continuous_path ω)) t ω := by
  let K := fun t ω => σ ((Z (i ω)).path t ω)
  have hKa : StronglyAdapted ℱ K := fun t =>
    hσc.comp_stronglyMeasurable (scalar_countable_start_adapted hi Z t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσc.comp ((Z (i ω)).continuous_path ω)
  have hlocal (j : J) := continuousLocalIto_prefix_locality hB ℱ hBa hind
    K (fun s ω => σ ((Z j).path s ω)) hKa
    (fun s => hσc.comp_stronglyMeasurable ((Z j).adapted s)) hKc
    (Eventually.of_forall fun ω => hσc.comp ((Z j).continuous_path ω))
  filter_upwards [ae_all_iff.mpr hlocal, ae_all_iff.mpr (fun j => (Z j).equation)]
    with ω hlocal heq t
  rw [hlocal (i ω) t (fun _ _ => rfl) t le_rfl]
  exact heq (i ω) t

/-- The countable selection as an actual random-start solution, retaining
its path and initial value at every sample. -/
def countableStartScalarSolution :
    RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc (fun ω => a (i ω)) where
  path t ω := (Z (i ω)).path t ω
  adapted := scalar_countable_start_adapted hi Z
  continuous_path ω := (Z (i ω)).continuous_path ω
  initial ω := (Z (i ω)).initial ω
  equation := scalar_countable_start_equation hi Z

/-- Every actual solution started from the same countably valued initial state
is indistinguishable from this selection of deterministic-start solutions. -/
theorem canonical_scalar_eq_countable_start {L : ℝ≥0} (hσ : LipschitzWith L σ)
    (ξ : Ω → ℝ) (hξ : ξ =ᵐ[P] fun ω => a (i ω))
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXeq : ∀ t, X t =ᵐ[P] fun ω => ξ ω +
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X s ω))
        (fun s => hσc.comp_stronglyMeasurable (hXa s))
        (hXc.mono fun _ hc => hσc.comp hc) t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = (Z (i ω)).path t ω := by
  exact canonical_scalar_pathwise_unique hB ℱ hBa hind hσ ξ X
    (fun t ω => (Z (i ω)).path t ω) hXa (scalar_countable_start_adapted hi Z) hXc
    (Eventually.of_forall fun ω => (Z (i ω)).continuous_path ω) hXeq (fun t => by
      filter_upwards [scalar_countable_start_equation hi Z, hξ] with ω he hh
      exact (he t).trans (congrArg (· + _) hh.symm))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
