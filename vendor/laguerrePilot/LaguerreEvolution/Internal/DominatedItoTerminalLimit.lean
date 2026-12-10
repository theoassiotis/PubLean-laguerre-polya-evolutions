module

public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
public import LaguerreEvolution.Internal.RealL2DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! Dominated limits for actual cutoff classes and their actual terminal integrals. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma predictable_cutoff_dominated_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℕ → ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ) (C T : ℝ≥0)
    (H : ℕ → predictableL2Closure ℱ P) (G : predictableL2Closure ℱ P)
    (hH : ∀ n, ((H n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K n) T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T)
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖K n t ω‖ ≤ (C : ℝ))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => K n t ω) atTop (𝓝 (L t ω))) :
    Tendsto H atTop (𝓝 G) := by
  let F := fun n => horizonIntegrand (K n) T
  have hf (n) : MemLp (F n) 2 (volume.prod P) :=
    (memLp_congr_ae (hH n)).mp (Lp.memLp (H n).val)
  have hdom (n) : ∀ᵐ z ∂volume.prod P,
      ‖F n z‖ ≤ ‖(itoTimeWindow T).indicator (fun _ => (C : ℝ)) z‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae (hb n)] with z hz
    by_cases hw : z ∈ itoTimeWindow T
    · simpa only [F, horizonIntegrand, indicator_of_mem hw, Real.norm_of_nonneg C.coe_nonneg] using hz z.1.toNNReal
    · simp only [F, horizonIntegrand, indicator_of_notMem hw, norm_zero, le_refl]
  have hlim' : ∀ᵐ z ∂volume.prod P,
      Tendsto (fun n => F n z) atTop (𝓝 (horizonIntegrand L T z)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hlim] with z hz
    by_cases hw : z ∈ itoTimeWindow T
    · simpa only [F, horizonIntegrand, indicator_of_mem hw] using hz z.1.toNNReal
    · simp only [F, horizonIntegrand, indicator_of_notMem hw]
      exact tendsto_const_nhds
  obtain ⟨hg, hc⟩ := realL2_dominated_limit F (horizonIntegrand L T)
    ((itoTimeWindow T).indicator (fun _ => (C : ℝ))) hf (horizonBound_memLp_two T C) hdom hlim'
  have hgc : hg.toLp (horizonIntegrand L T) = G.val := Lp.ext (hg.coeFn_toLp.trans hG.symm)
  have hfc (n) : (hf n).toLp (F n) = (H n).val := Lp.ext ((hf n).coeFn_toLp.trans (hH n).symm)
  simp only [hgc, hfc] at hc
  exact tendsto_subtype_rng.mpr hc

lemma ito_terminal_dominated_tendstoInMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℕ → ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ) (C T : ℝ≥0)
    (H : ℕ → predictableL2Closure ℱ P) (G : predictableL2Closure ℱ P)
    (hH : ∀ n, ((H n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K n) T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T)
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖K n t ω‖ ≤ (C : ℝ))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => K n t ω) atTop (𝓝 (L t ω))) :
    TendstoInMeasure P (fun n => itoTerminalIsometry hB ℱ hBa hind (H n)) atTop
      (itoTerminalIsometry hB ℱ hBa hind G) := by
  exact tendstoInMeasure_of_tendsto_Lp (itoTerminalIsometry_tendsto hB ℱ hBa hind atTop H G
    (predictable_cutoff_dominated_tendsto ℱ K L C T H G hH hG hb hlim))

end LaguerreGeneral.Internal
