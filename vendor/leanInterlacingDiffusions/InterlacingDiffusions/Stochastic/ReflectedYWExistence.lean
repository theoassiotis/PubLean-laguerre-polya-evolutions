module

public import InterlacingDiffusions.Stochastic.ReflectedYWApproximationFamily
public import InterlacingDiffusions.Stochastic.ReflectedYWExistenceLimit
public import InterlacingDiffusions.Stochastic.ReflectedYWExistenceIdentification
public import InterlacingDiffusions.Stochastic.ReflectedApproximationFamilyCauchy
import Mathlib.Tactic

/-! Genuine general YW reflected existence on a bounded deterministic state
interval and arbitrary finite separated prefix. All approximating reflected
solutions, Cauchy dominators, continuous limits, and final coefficient integral
identifications are constructed by the imported checked producers. The usual
completeness and deterministic all-sample wall restrictions remain explicit.
This is not the full CLG weak-law or random-lifetime theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem exists_bounded_yw_reflected_on_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Cb R : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (hσ : ContinuousOn σ (Icc (-(R : ℝ)) (R : ℝ)))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ∀ y ∈ Icc (-(R : ℝ)) (R : ℝ),
      x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ (R : ℝ)) :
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
          I t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H

 := by
  obtain ⟨F⟩ := exists_reflected_yw_approximation_family hB ℱ hBa hind hnull b σ Lb Cb R
    hbL hb hσ hρ c hnoise ξ hξa l u hl hu T hsep hinitL hinitU hwallBound
  have hξ2 := memLp_initial_of_deterministic_wall_bound (P := P) ℱ ξ hξa l u R
    hinitL hinitU (fun ω => hwallBound ω 0 bot_le)
  have hab : -(R : ℝ) ≤ (R : ℝ) := by linarith [R.coe_nonneg]
  obtain ⟨Cσ, hCσ, _⟩ := Analysis.exists_bounded_lipschitz_approximation_Icc_of_continuousOn
    σ (-(R : ℝ)) (R : ℝ) hab hσ
  let σe := Analysis.retractCoefficient σ (-(R : ℝ)) (R : ℝ) hab
  have hσec : Continuous σe := (Analysis.retractCoefficient_uniformContinuous hab hσ).continuous
  have hσeb (x : ℝ) : ‖σe x‖ ≤ (Cσ : ℝ) := Analysis.retractCoefficient_bounded hab Cσ hCσ x
  have hσeD (x : ℝ) (hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)) : σe x = σ x :=
    Analysis.retractCoefficient_eq hab hx
  have hcauchy := F.uniform_l2_cauchy hσ Lb Cb hbL hb
  obtain ⟨f, hf, U, hU2, hUbound, hUenergy⟩ :=
    exists_geometric_subsequence_of_uniform_L2_cauchy
      (fun n => additiveReflectedPath (F.data n)) T hcauchy
  have hDinput (n : ℕ) := reflected_prefix_input_eq b ξ
    (additiveReflectedPath (F.data n)) (F.integral n) (F.data n) T (F.equation n)
  have hε : Tendsto (fun n => (F.error (f n) : ℝ)) atTop (𝓝 0) :=
    F.error_tendsto.comp hf.tendsto_atTop
  have happ (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)) :
      ‖F.coefficient (f n) x - σe x‖ ≤ (F.error (f n) : ℝ) := by
    rw [hσeD x hx]
    exact F.coefficient_error (f n) x hx
  obtain ⟨E, J, hwall, hXa, hnet, hinit, hJa, hJm, hJc, hJ2, heq, hraw⟩ :=
    exists_bounded_reflected_limit_of_geometric_approximants hB ℱ hBa hind hnull b σe
      Lb Cb Cσ R hbL hσec hb hσeb ξ hξa hξ2 l u hl hu T hsep hinitL hinitU hwallBound
      (fun n => F.coefficient (f n)) F.noiseCap
      (fun n => (F.coefficient_lipschitz (f n)).continuous)
      (fun n => F.coefficient_bound (f n)) (fun n => F.error (f n)) hε happ
      (fun n => F.data (f n)) (fun n => F.integral (f n))
      (fun n => F.walls (f n)) (fun n => F.path_adapted (f n))
      (fun n => hDinput (f n)) (fun n => F.terminal (f n))
      (fun n => F.integral_martingale (f n)) (fun n => F.integral_continuous (f n))
      (fun n => F.integral_memLp (f n)) U hU2 hUbound hUenergy
  have hbound := reflectedPath_bounded_of_stopped_walls E l u T R hwall hwallBound
  have hcoeff : (fun t ω => σe (additiveReflectedPath E t ω)) =
      (fun t ω => σ (additiveReflectedPath E t ω)) := by
    funext t ω
    exact hσeD _ (abs_le.mp (hbound ω t))
  refine ⟨E, J, hwall, hXa, hnet, hinit, hJa, hJm, hJc, hJ2, heq, ?_⟩
  intro t ht
  obtain ⟨H, hH, hJH⟩ := hraw t ht
  rw [hcoeff] at hH
  exact ⟨H, hH, hJH⟩

end InterlacingDiffusions.Stochastic
