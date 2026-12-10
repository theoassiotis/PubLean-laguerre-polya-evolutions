module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallIndependence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CountableRestartMixture
public import MatrixBougerol.ContinuousLocalItoLocality

/-! Initially measurable countable choices among genuine fixed-wall prefixes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The existing actual reflected prefix equation specialized to two
constant walls and a deterministic cap. -/
abbrev FixedWallPrefixEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (l u : ℝ) (T : ℝ≥0) :=
  ReflectedPrefixEquation P B hB ℱ hBa hind σ b
    (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0}
  {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] {i : Ω → J}

/-- An initial countable branch choice retains the exact reflected
equation and both contact regulators of the chosen branch. -/
def countableFixedWallPrefix (hi : Measurable[ℱ 0] i)
    (Z : J → FixedWallPrefixEquation P B hB ℱ hBa hind σ b l u T) :
    FixedWallPrefixEquation P B hB ℱ hBa hind σ b l u T := by
  let X := fun t ω => (Z (i ω)).path t ω
  let K := fun t ω => (Z (i ω)).noise t ω
  let D := fun t ω => (Z (i ω)).drift t ω
  let L := fun ω => (Z (i ω)).lowerPush ω
  let U := fun ω => (Z (i ω)).upperPush ω
  have ha (F : J → ℝ≥0 → Ω → ℝ) (hF : ∀ j, StronglyAdapted ℱ (F j)) :
      StronglyAdapted ℱ (fun t ω => F (i ω) t ω) := fun t => by
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_countable_select (hi.mono (ℱ.mono (zero_le : 0 ≤ t)) le_rfl)
      (fun j => (hF j t).measurable)).stronglyMeasurable
  have hKa : StronglyAdapted ℱ K := ha _ (fun j => (Z j).noise_adapted)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    (ae_all_iff.mpr fun j => (Z j).noise_continuous).mono fun ω h => h (i ω)
  refine {
    path := X
    noise := K
    drift := D
    lowerPush := L
    upperPush := U
    adapted := ha _ (fun j => (Z j).adapted)
    continuous_path := (ae_all_iff.mpr fun j => (Z j).continuous_path).mono fun ω h => h (i ω)
    continuous_lower := (ae_all_iff.mpr fun j => (Z j).continuous_lower).mono fun ω h => h (i ω)
    continuous_upper := (ae_all_iff.mpr fun j => (Z j).continuous_upper).mono fun ω h => h (i ω)
    lower_zero := (ae_all_iff.mpr fun j => (Z j).lower_zero).mono fun ω h => h (i ω)
    upper_zero := (ae_all_iff.mpr fun j => (Z j).upper_zero).mono fun ω h => h (i ω)
    regulator_adapted := ha _ (fun j => (Z j).regulator_adapted)
    lower_bound := (ae_all_iff.mpr fun j => (Z j).lower_bound).mono fun ω h => h (i ω)
    upper_bound := (ae_all_iff.mpr fun j => (Z j).upper_bound).mono fun ω h => h (i ω)
    lower_contact := (ae_all_iff.mpr fun j => (Z j).lower_contact).mono fun ω h => h (i ω)
    upper_contact := (ae_all_iff.mpr fun j => (Z j).upper_contact).mono fun ω h => h (i ω)
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := ha _ (fun j => (Z j).drift_adapted)
    drift_continuous := (ae_all_iff.mpr fun j => (Z j).drift_continuous).mono fun ω h => h (i ω)
    drift_integrable := (ae_all_iff.mpr fun j => (Z j).drift_integrable).mono fun ω h => h (i ω)
    noise_prefix := (ae_all_iff.mpr fun j => (Z j).noise_prefix).mono fun ω h => h (i ω)
    drift_prefix := (ae_all_iff.mpr fun j => (Z j).drift_prefix).mono fun ω h => h (i ω)
    integral_equation := ?_ }
  have hLoc (j : J) := continuousLocalIto_prefix_locality hB ℱ hBa hind K (Z j).noise
    hKa (Z j).noise_adapted hKc (Z j).noise_continuous
  filter_upwards [ae_all_iff.mpr (fun j => (Z j).integral_equation),ae_all_iff.mpr hLoc]
    with ω hEq hLoc t ht
  have h := hLoc (i ω) t (fun s _ => rfl) t le_rfl
  change X t ω - X 0 ω -
    (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) - (L ω t-U ω t) =
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω
  rw [h]
  exact hEq (i ω) t ht

@[simp] theorem countableFixedWallPrefix_path (hi : Measurable[ℱ 0] i)
    (Z : J → FixedWallPrefixEquation P B hB ℱ hBa hind σ b l u T) (t : ℝ≥0) (ω : Ω) :
    (countableFixedWallPrefix hi Z).path t ω = (Z (i ω)).path t ω := rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
