module

public import LaguerreEvolution.Internal.CoupledPicardLimitEquation
public import LaguerreEvolution.Internal.VectorPicardGlobalConstruction
import Mathlib.Tactic

/-! Pass the actual coupled Picard equation to an unfrozen global limit.
Frozen-target use of the local limit theorem retains the actual raw coefficients. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

lemma timeIntegral_freeze {Ω : Type*} (K : ℝ≥0 → Ω → ℝ)
    (T S : ℝ≥0) (hS : S ≤ T) (ω : Ω) :
    (∫ r in Ioc (0 : ℝ) (S : ℝ), K (min r.toNNReal T) ω) =
      ∫ r in Ioc (0 : ℝ) (S : ℝ), K r.toNNReal ω := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hs : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hS
  rw [min_eq_left hs]

set_option backward.isDefEq.respectTransparency false in
lemma coupled_picard_global_limit_fixed_time_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (d : ℕ) (b σ : (Fin d → ℝ) → ℝ) (hbc : Continuous b) (hσc : Continuous σ) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (i : Fin d) (ξ : Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ)
    (I : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → Fin d → ℝ) (S : ℝ≥0)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hrec : ∀ᵐ ω ∂P, ∀ k t, X (k + 1) t ω i = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X k r.toNNReal ω)) + I k t ω)
    (hIt : ∀ k, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω)) S ∧
        I k S =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (J : Ω → ℝ) (G : predictableL2Closure ℱ P)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) S)
    (hJ : J =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) :
    (fun ω => Y S ω i) =ᵐ[P] (fun ω => ξ ω +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J ω) := by
  have hGf : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => σ (Y (min t S) ω)) S := by
    simpa only [horizonIntegrand_freeze (fun t ω => σ (Y t ω)) S S le_rfl] using hG
  have he := coupled_picard_limit_fixed_time_equation hB ℱ hBa hind d b σ hbc hσc Cb Cσ hb hσ
    i ξ X I (fun t ω => Y (min t S) ω) S S le_rfl hXc
    (hlim.mono fun _ h t => h (min t S)) hrec hIt J G hGf hJ
  filter_upwards [he] with ω hω
  simpa only [min_self, timeIntegral_freeze (fun t ω => b (Y t ω)) S S le_rfl ω] using hω

lemma continuous_coupled_global_sde_of_fixed_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (b : (Fin d → ℝ) → ℝ) (hbc : Continuous b) (i : Fin d) (ξ : Ω → ℝ)
    (Y : ℝ≥0 → Ω → Fin d → ℝ) (J : ℝ≥0 → Ω → ℝ)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (heq : ∀ S, (fun ω => Y S ω i) =ᵐ[P] (fun ω => ξ ω +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J S ω)) :
    ∀ᵐ ω ∂P, ∀ S, Y S ω i = ξ ω +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J S ω := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => ξ ω +
    (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + J t ω
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hYc, hJc] with ω hy hj
    exact (continuous_const.add (continuous_time_integral_of_path
      (fun t ω => b (Y t ω)) ω (hbc.comp hy))).add hj
  exact continuous_process_indistinguishable (fun t ω => Y t ω i) Z
    (hYc.mono fun _ h => (continuous_apply i).comp h) hZc heq

end LaguerreGeneral.Internal
