module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLipschitzPrefix
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction
import Mathlib.Tactic

/-! Package actual bounded reflected outputs as original-coefficient prefix
SDE data. Only the actual noise process is bounded; the original coefficient
need not be bounded outside the realized compact state range. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

def reflectedPrefixEquationOfBoundedNoiseData (b σ : ℝ → ℝ) (hbc : Continuous b) (hσc : Continuous σ)
    (Cσ : ℝ≥0)
    (l u : Ω → C(ℝ≥0, ℝ)) (T : ℝ≥0) (D : Ω → Reflection.GlobalData)
    (hσb : ∀ ω t, ‖σ (additiveReflectedPath D t ω)‖ ≤ (Cσ : ℝ))
    (hwall : ∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
      (D ω).upper = Reflection.stoppedContinuous (u ω) T)
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hnet : StronglyAdapted ℱ (fun t ω => additiveReflectedLower D ω t - additiveReflectedUpper D ω t))
    (J : ℝ≥0 → Ω → ℝ) (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hrec : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω - additiveReflectedPath D 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) -
      (additiveReflectedLower D ω t - additiveReflectedUpper D ω t) = J t ω)
    (hJI : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
          J t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T) := by
  let X := additiveReflectedPath D
  let K := fun t ω => σ (X t ω)
  let a := fun t ω => b (X t ω)
  have hXc (ω) : Continuous (fun t => X t ω) := (Reflection.globalMap (D ω)).continuous
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := Eventually.of_forall fun ω => hσc.comp (hXc ω)
  have hcan := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB) (hBa := hBa) (hind := hind)
    K hKa hKc Cσ (Eventually.of_forall fun ω t => hσb ω t) J hJc T hJI
  refine {
    path := X
    noise := K
    drift := a
    lowerPush := additiveReflectedLower D
    upperPush := additiveReflectedUpper D
    adapted := hXa
    continuous_path := Eventually.of_forall hXc
    continuous_lower := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).continuous_lower
    continuous_upper := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).continuous_upper
    lower_zero := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).lower_zero
    upper_zero := Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).upper_zero
    regulator_adapted := hnet
    lower_bound := ?_
    upper_bound := ?_
    lower_contact := ?_
    upper_contact := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := fun t => hbc.comp_stronglyMeasurable (hXa t)
    drift_continuous := Eventually.of_forall fun ω => hbc.comp (hXc ω)
    drift_integrable := Eventually.of_forall fun ω s t =>
      ((hbc.comp (hXc ω)).comp continuous_real_toNNReal).intervalIntegrable s t
    noise_prefix := Eventually.of_forall fun _ _ _ => rfl
    drift_prefix := Eventually.of_forall fun _ _ _ => rfl
    integral_equation := ?_ }
  · exact Eventually.of_forall fun ω t ht => by
      have h := (Reflection.globalSolution (D ω)).lower_bound t
      change (D ω).lower t ≤ X t ω at h
      simpa only [(hwall ω).1, Reflection.stoppedContinuous_apply, min_eq_left ht] using h
  · exact Eventually.of_forall fun ω t ht => by
      have h := (Reflection.globalSolution (D ω)).upper_bound t
      change X t ω ≤ (D ω).upper t at h
      simpa only [(hwall ω).2, Reflection.stoppedContinuous_apply, min_eq_left ht] using h
  · apply Eventually.of_forall
    intro ω
    have hc := Reflection.TwoWallSolution.ae_lower_contact (Reflection.globalSolution (D ω))
    change ∀ᵐ t ∂(additiveReflectedLower D ω).measure, X t ω = (D ω).lower t at hc
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact ht.trans ((congrArg (fun f : C(ℝ≥0, ℝ) => f t) (hwall ω).1).trans
      (congrArg (fun s => l ω s) (min_eq_left hmem)))
  · apply Eventually.of_forall
    intro ω
    have hc := Reflection.TwoWallSolution.ae_upper_contact (Reflection.globalSolution (D ω))
    change ∀ᵐ t ∂(additiveReflectedUpper D ω).measure, X t ω = (D ω).upper t at hc
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact ht.trans ((congrArg (fun f : C(ℝ≥0, ℝ) => f t) (hwall ω).2).trans
      (congrArg (fun s => u ω s) (min_eq_left hmem)))
  · filter_upwards [hcan, hrec] with ω hc hr t ht
    exact (hr t ht).trans (hc t ht).symm

end InterlacingDiffusions.Stochastic
