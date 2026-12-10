module

public import InterlacingDiffusions.Stochastic.ReflectedYWExistence
public import InterlacingDiffusions.Analysis.DiffusionDriftExtensionYW
import Mathlib.Tactic

/-! Actual reflected YW existence with coefficients controlled only on an
arbitrary compact state interval. Literal retraction extends both coefficients;
the constructed actual state stays between its frozen walls, so both original
coefficients are recovered in the actual integral equations. The finite closed
prefix, deterministic state interval and all-sample separated wall assumptions
remain explicit. No random-lifetime or endpoint classification is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Frozen actual walls confined to a compact interval confine the actual
reflected state to that same interval, at all times. -/
lemma reflectedPath_mem_Icc_of_stopped_walls {Ω : Type*}
    (D : Ω → Reflection.GlobalData) (l u : Ω → C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (a c : ℝ)
    (hwall : ∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
      (D ω).upper = Reflection.stoppedContinuous (u ω) T)
    (hwallDomain : ∀ ω t, t ≤ T → a ≤ l ω t ∧ u ω t ≤ c) :
    ∀ ω t, additiveReflectedPath D t ω ∈ Icc a c := by
  intro ω t
  have hL := (Reflection.globalSolution (D ω)).lower_bound t
  have hU := (Reflection.globalSolution (D ω)).upper_bound t
  change (D ω).lower t ≤ additiveReflectedPath D t ω at hL
  change additiveReflectedPath D t ω ≤ (D ω).upper t at hU
  rw [(hwall ω).1] at hL
  rw [(hwall ω).2] at hU
  change l ω (min t T) ≤ additiveReflectedPath D t ω at hL
  change additiveReflectedPath D t ω ≤ u ω (min t T) at hU
  have hD := hwallDomain ω (min t T) (min_le_right _ _)
  exact ⟨hD.1.trans hL, hU.trans hD.2⟩

/-- Genuine reflected YW existence with only actual compact-domain
coefficient hypotheses. The global extensions used internally are constructed,
not extra assumptions on the original drift or diffusion. -/
theorem exists_yw_reflected_on_compact_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0)
    (hbL : LipschitzOnWith Lb b (Icc a c))
    (hσ : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hwallDomain : ∀ ω t, t ≤ T → a ≤ l ω t ∧ u ω t ≤ c) :
    ∃ D : Ω → Reflection.GlobalData, ∃ I : ℝ≥0 → Ω → ℝ,
      (∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
        (D ω).upper = Reflection.stoppedContinuous (u ω) T) ∧
      StronglyAdapted ℱ (additiveReflectedPath D) ∧
      StronglyAdapted ℱ (fun t ω =>
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      (∀ ω, additiveReflectedPath D 0 ω = ξ ω) ∧
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω +
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
          I t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  let R : ℝ≥0 := ⟨2 * (|a| + |c|), by positivity⟩
  have hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ (R : ℝ) := by
    intro ω t ht
    have hd := hwallDomain ω t ht
    have hsep' := (hsep ω t ht).le
    have hlcap := norm_le_sum_norms_of_between (l ω t) a c hd.1 (hsep'.trans hd.2)
    have hucap := norm_le_sum_norms_of_between (u ω t) a c (hd.1.trans hsep') hd.2
    change ‖l ω t‖ + ‖u ω t‖ ≤ 2 * (|a| + |c|)
    rw [Real.norm_eq_abs a, Real.norm_eq_abs c] at hlcap hucap
    linarith
  let be := Analysis.retractCoefficient b a c hac
  let σe := Analysis.retractCoefficient σ a c hac
  obtain ⟨Cb, hbeL, hbeD, hbeB⟩ := Analysis.bounded_lipschitz_drift_extension_Icc b a c hac Lb hbL
  have hσec : Continuous σe := (Analysis.retractCoefficient_uniformContinuous hac hσ).continuous
  have hnoisee : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ∀ y ∈ Icc (-(R : ℝ)) (R : ℝ),
      x ≠ y → (σe x - σe y) ^ 2 ≤ (K : ℝ) * ρ |x - y| := by
    intro x _hx y _hy hxy
    exact Analysis.yw_bound_retractCoefficient hac hρ K hnoise hxy
  obtain ⟨D, I, hwall, hXa, hnet, hinit, hIa, hIm, hIc, hI2, heq, hraw⟩ :=
    exists_bounded_yw_reflected_on_prefix hB ℱ hBa hind hnull be σe Lb Cb R
      hbeL hbeB hσec.continuousOn hρ K hnoisee ξ hξa l u hl hu T hsep hinitL hinitU hwallBound
  have hdomain := reflectedPath_mem_Icc_of_stopped_walls D l u T a c hwall hwallDomain
  have hbpath : ∀ ω t, be (additiveReflectedPath D t ω) = b (additiveReflectedPath D t ω) :=
    fun ω t => hbeD _ (hdomain ω t)
  have hσpath : (fun t ω => σe (additiveReflectedPath D t ω)) =
      (fun t ω => σ (additiveReflectedPath D t ω)) := by
    funext t ω
    exact Analysis.retractCoefficient_eq hac (hdomain ω t)
  refine ⟨D, I, hwall, hXa, hnet, hinit, hIa, hIm, hIc, hI2, ?_, ?_⟩
  · filter_upwards [heq] with ω he t ht
    simpa only [hbpath] using he t ht
  · intro t ht
    obtain ⟨H, hH, hIH⟩ := hraw t ht
    rw [hσpath] at hH
    exact ⟨H, hH, hIH⟩

end InterlacingDiffusions.Stochastic
