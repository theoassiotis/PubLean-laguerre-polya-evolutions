module

public import LaguerreEvolution.Internal.CoupledPicardLimitDrift
import Mathlib.Tactic

/-! Pass the actual Picard drift and terminal stochastic integrals to the limit.
Continuity upgrades the fixed-time identity to one common horizon event. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma coupled_picard_limit_fixed_time_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (d : ℕ) (b σ : (Fin d → ℝ) → ℝ) (hbc : Continuous b) (hσc : Continuous σ) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (i : Fin d) (ξ : Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ)
    (I : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → Fin d → ℝ)
    (T S : ℝ≥0) (hS : S ≤ T)
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => X n (min t T) ω) atTop (𝓝 (Y t ω)))
    (hrec : ∀ᵐ ω ∂P, ∀ n t, X (n + 1) t ω i = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + I n t ω)
    (hIt : ∀ n, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X n t ω)) S ∧
        I n S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (J : Ω → ℝ) (G : predictableL2Closure ℱ P)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) S)
    (hJ : J =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) :
    (fun ω => Y S ω i) =ᵐ[P] (fun ω => ξ ω + (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J ω) := by
  choose H hH hHI using hIt
  let K := fun n t ω => σ (X n (min t T) ω)
  have hHf (n) : ((H n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K n) S := by
    simpa only [K, horizonIntegrand_freeze (fun t ω => σ (X n t ω)) T S hS] using hH n
  have hKl : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => K n t ω) atTop (𝓝 (σ (Y t ω))) := by
    filter_upwards [hlim] with ω hω t
    exact (hσc.tendsto _).comp (hω t)
  have hconv := ito_terminal_dominated_tendstoInMeasure hB ℱ hBa hind K
    (fun t ω => σ (Y t ω)) Cσ S H G hHf hG
    (fun n => Eventually.of_forall fun ω t => hσ (X n (min t T) ω)) hKl
  let R := fun ω => Y S ω i - ξ ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)
  have hp : ∀ᵐ ω ∂P, Tendsto (fun n => itoTerminalIsometry hB ℱ hBa hind (H n) ω) atTop (𝓝 (R ω)) := by
    filter_upwards [hlim, bounded_coupled_picard_drift_tendsto d b hbc Cb hb X Y T hXc hlim,
      hrec, ae_all_iff.mpr hHI] with ω hl hd hr hi
    have hxV : Tendsto (fun n => X n S ω) atTop (𝓝 (Y S ω)) := by
      simpa only [min_eq_left hS] using hl S
    have hx : Tendsto (fun n => X n S ω i) atTop (𝓝 (Y S ω i)) :=
      ((continuous_apply i).tendsto _).comp hxV
    have hxs := hx.comp (tendsto_add_atTop_nat 1)
    have hh := (hxs.sub_const (ξ ω)).sub (hd S hS)
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      change X (n + 1) S ω i - ξ ω -
        (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X n r.toNNReal ω)) =
          itoTerminalIsometry hB ℱ hBa hind (H n) ω
      rw [hr n S, ← hi n]
      ring
  have heq : R =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n => (Lp.memLp _).aestronglyMeasurable) hp) hconv
  filter_upwards [heq, hJ] with ω he hj
  dsimp only [R] at he
  linarith only [he, hj]

lemma continuous_coupled_local_sde_of_fixed_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (b : (Fin d → ℝ) → ℝ) (hbc : Continuous b) (i : Fin d) (ξ : Ω → ℝ)
    (Y : ℝ≥0 → Ω → Fin d → ℝ) (J : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (heq : ∀ S ≤ T, (fun ω => Y S ω i) =ᵐ[P] (fun ω => ξ ω +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J S ω)) :
    ∀ᵐ ω ∂P, ∀ S ≤ T, Y S ω i = ξ ω +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J S ω := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => ξ ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + J t ω
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hYc, hJc] with ω hy hj
    exact (continuous_const.add (continuous_time_integral_of_path (fun t ω => b (Y t ω)) ω (hbc.comp hy))).add hj
  have hYf : ∀ᵐ ω ∂P, Continuous (fun t => Y (min t T) ω i) :=
    hYc.mono fun _ h => ((continuous_apply i).comp h).comp (continuous_id.min continuous_const)
  have hZf : ∀ᵐ ω ∂P, Continuous (fun t => Z (min t T) ω) :=
    hZc.mono fun _ h => h.comp (continuous_id.min continuous_const)
  have h := continuous_process_indistinguishable (fun t ω => Y (min t T) ω i)
    (fun t ω => Z (min t T) ω) hYf hZf (fun t => heq (min t T) (min_le_right _ _))
  filter_upwards [h] with ω hω S hS
  simpa only [min_eq_left hS] using hω S

end LaguerreGeneral.Internal
