module

public import InterlacingDiffusions.Stochastic.ReflectedYWLocalCoefficients
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePrefix
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence
import Mathlib.Tactic

/-! Canonical scalar prefix packaging with hypotheses only on the actual
compact coefficient domain. Continuous retractions are an internal device. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The genuine compact-only scalar YW constructor in the canonical
prefix-equation interface, retaining the actual scalar reflection data. -/
theorem exists_compact_reflected_prefix_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0)
    (hbL : LipschitzOnWith Lb b (Icc a c)) (hσ : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hwallDomain : ∀ ω t, t ≤ T → a ≤ l ω t ∧ u ω t ≤ c) :
    ∃ D : Ω → Reflection.GlobalData,
    ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T),
      S.path = additiveReflectedPath D ∧
      S.lowerPush = additiveReflectedLower D ∧ S.upperPush = additiveReflectedUpper D ∧
      (∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
        (D ω).upper = Reflection.stoppedContinuous (u ω) T) ∧
      (∀ ω, S.path 0 ω = ξ ω) ∧ (∀ ω t, S.path t ω ∈ Icc a c) := by
  obtain ⟨D, I, hwall, hXa, hnet, hinit, _, _, hIc, _, heq, hraw⟩ :=
    exists_yw_reflected_on_compact_prefix hB ℱ hBa hind hnull b σ a c hac Lb hbL hσ
      hρ K hnoise ξ hξa l u hl hu T hsep hinitL hinitU hwallDomain
  have hdom := reflectedPath_mem_Icc_of_stopped_walls D l u T a c hwall hwallDomain
  let be := Analysis.retractCoefficient b a c hac
  let se := Analysis.retractCoefficient σ a c hac
  have hbc : Continuous be :=
    (Analysis.lipschitzWith_retractCoefficient_of_lipschitzOnWith hac hbL).continuous
  have hsc : Continuous se := (Analysis.retractCoefficient_uniformContinuous hac hσ).continuous
  have hbpath (ω t) : be (additiveReflectedPath D t ω) = b (additiveReflectedPath D t ω) :=
    Analysis.retractCoefficient_eq hac (hdom ω t)
  have hspath (ω t) : se (additiveReflectedPath D t ω) = σ (additiveReflectedPath D t ω) :=
    Analysis.retractCoefficient_eq hac (hdom ω t)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  let Cσ := Real.toNNReal A
  have hσb (ω t) : ‖se (additiveReflectedPath D t ω)‖ ≤ (Cσ : ℝ) := by
    rw [hspath]
    exact (hA _ (hdom ω t)).trans (Real.le_coe_toNNReal A)
  have hrec : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω -
      additiveReflectedPath D 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), be (additiveReflectedPath D r.toNNReal ω)) -
      (additiveReflectedLower D ω t - additiveReflectedUpper D ω t) = I t ω := by
    filter_upwards [heq] with ω h t ht
    rw [hinit ω]
    simp only [hbpath]
    linarith only [h t ht]
  have hraw' : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => se (additiveReflectedPath D s ω)) t ∧
          I t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    simpa only [hspath] using hraw
  let A := reflectedPrefixEquationOfBoundedNoiseData (hB := hB) be se hbc hsc Cσ
    l u T D hσb hwall hXa hnet I hIc hrec hraw'
  let S := A.congrCoefficients σ b
    (Eventually.of_forall fun ω t _ => hspath ω t)
    (Eventually.of_forall fun ω t _ => hbpath ω t)
  exact ⟨D, S, rfl, rfl, rfl, hwall, hinit, hdom⟩

end InterlacingDiffusions.Stochastic
