import ISDE.Intertwiners.PhysicalSmallTime
import ISDE.Intertwiners.PathTestTightness
import ISDE.Finite.MatrixTraceContainment
import OrbitalBeta.Foundations.WeakLawTightness

/-! Tightness for the actual finite matrix spectral laws embedded by (41),
with compact containment from the trace equation and scalar moduli from the
linked finite-core semigroup approximation. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open ISDE.Finite

/-- The pointwise embedding (41) of an unscaled spectral path. -/
noncomputable def embedUnscaledPath {N : ℕ} (p : Path (WFin N)) : Path OmegaPlus :=
  ⟨fun t => embedUnscaled (p t), continuous_embedUnscaled.comp p.continuous⟩

theorem measurable_embedUnscaledPath {N : ℕ} :
    Measurable (embedUnscaledPath : Path (WFin N) → Path OmegaPlus) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    continuous_embedUnscaled.measurable.comp (ContinuousMap.measurable_eval t)

/-- The law of the actual embedded finite spectral path from an arbitrary
finite-level initial law. -/
noncomputable def finiteMatrixEmbeddedPathLaw (η : ℝ) (n : ℕ) (ν : ProbabilityMeasure (WFin (n+1))) :
    ProbabilityMeasure (Path OmegaPlus) :=
  (pathLaw (finiteMatrixSpectralPathFamily η (n+1)) ν).map embedUnscaledPath

private theorem initialMassTails_of_tendsto (ν : ∀ n, ProbabilityMeasure (WFin (n+1)))
    {νLim : ProbabilityMeasure OmegaPlus}
    (hν : Tendsto (fun n => (ν n).map embedUnscaled) atTop (𝓝 νLim))
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ B : ℝ≥0, ∀ n, (ν n).toMeasure {x | B < gamma (embedUnscaled x)} ≤ (r:ℝ≥0∞) := by
  let m (x : OmegaPlus) : ℝ := gamma x
  have hm : Continuous m := continuous_subtype_val.comp continuous_gamma
  have hlim : Tendsto (fun n => ((ν n).map embedUnscaled).map m) atTop (𝓝 (νLim.map m)) :=
    ((ProbabilityMeasure.continuous_map hm).tendsto _).comp hν
  obtain ⟨B,hB,hTail⟩ := OrbitalBeta.Foundations.uniform_abs_tails_of_probabilityMeasure_tendsto
    hlim (r:ℝ) (NNReal.coe_pos.mpr hr)
  refine ⟨B.toNNReal,fun n => ?_⟩
  have hs : MeasurableSet {z : ℝ | B < |z|} := isOpen_lt continuous_const continuous_abs |>.measurableSet
  have hSet : embedUnscaled ⁻¹' (m ⁻¹' {z : ℝ | B < |z|}) =
      {x : WFin (n+1) | B.toNNReal < gamma (embedUnscaled x)} := by
    ext x
    change B < |m (embedUnscaled x)| ↔ B.toNNReal < gamma (embedUnscaled x)
    rw [abs_of_nonneg (gamma (embedUnscaled x)).coe_nonneg, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hB]
  have ht := hTail n
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hm.measurable hs, Measure.map_apply continuous_embedUnscaled.measurable
      (hm.measurable hs), hSet, ENNReal.ofReal_coe_nnreal] at ht
  exact ht.le

private theorem embeddedPath_compactContainment (η : ℝ) (ν : ∀ n, ProbabilityMeasure (WFin (n+1)))
    (hν : ∀ (r : ℝ≥0), 0 < r →
      ∃ B : ℝ≥0, ∀ n, (ν n).toMeasure {x | B < gamma (embedUnscaled x)} ≤ (r:ℝ≥0∞))
    (T : Time) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set OmegaPlus, IsCompact K ∧ ∀ n,
      (finiteMatrixEmbeddedPathLaw η n (ν n)).toMeasure (pathRangeExit T K) ≤ ε := by
  obtain ⟨b,hb,hSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne'
    (fun _ : Unit => (2:ℝ≥0∞)) (by simp)
  let r := b ()
  have hr : 0 < r := hb ()
  have hr₂ : (r:ℝ≥0∞) + (r:ℝ≥0∞) < ε := by simpa [r,two_mul] using hSum
  obtain ⟨B,hMass⟩ := hν r hr
  obtain ⟨K,hK,hExit⟩ := exists_compact_finiteMatrixSpectralPathKernel_containment η T B (NNReal.coe_pos.mpr hr)
  refine ⟨K,hK,fun n => ?_⟩
  let A := pathRangeExit T K
  let D := {x : WFin (n+1) | B < gamma (embedUnscaled x)}
  let C := embedUnscaledPath (N := n+1) ⁻¹' A
  let L := finiteMatrixSpectralPathKernel η (n+1)
  have hA : MeasurableSet A := by
    simpa only [compl_compl] using (isClosed_compl_pathRangeExit T hK.isClosed).measurableSet.compl
  have hC : MeasurableSet C := measurable_embedUnscaledPath hA
  have hD : MeasurableSet D := (isOpen_lt continuous_const
    (continuous_gamma.comp continuous_embedUnscaled)).measurableSet
  have hBound (x : WFin (n+1)) : L x C ≤ (r:ℝ≥0∞) + D.indicator 1 x := by
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact ((measure_mono (subset_univ C)).trans_eq measure_univ).trans (le_add_of_nonneg_left zero_le)
    · rw [Set.indicator_of_notMem hx,add_zero]
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
      exact hExit (n+1) (Nat.succ_pos n) x (le_of_not_gt hx)
  change ((pathLaw (finiteMatrixSpectralPathFamily η (n+1)) (ν n)).map embedUnscaledPath).toMeasure A ≤ ε
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_embedUnscaledPath hA]
  change (L ∘ₘ (ν n).toMeasure) C ≤ ε
  rw [Measure.bind_apply hC L.aemeasurable]
  apply (lintegral_mono hBound).trans
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one hD]
  exact (add_le_add le_rfl (hMass n)).trans hr₂.le

/-- Tightness of the physical finite spectral path laws under convergence
of the embedded initial laws. The remaining source hypothesis is the
graph-norm generator core at each finite level. -/
theorem isTightMeasureSet_inverseLaguerre_embeddedPaths_of_finite_symmetric_core (η : ℝ)
    (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1))) (ν : ∀ n, ProbabilityMeasure (WFin (n+1)))
    {νLim : ProbabilityMeasure OmegaPlus}
    (hν : Tendsto (fun n => (ν n).map embedUnscaled) atTop (𝓝 νLim)) :
    IsTightMeasureSet (range fun n => (finiteMatrixEmbeddedPathLaw η n (ν n)).toMeasure) := by
  letI : MetricSpace OmegaPlus := TopologicalSpace.metrizableSpaceMetric OmegaPlus
  apply isTightMeasureSet_of_pathTestBounds
  · intro T r hr
    obtain ⟨K,hK,hBound⟩ := embeddedPath_compactContainment η ν (initialMassTails_of_tendsto ν hν) T r hr
    exact ⟨K,hK,by rintro _ ⟨n,rfl⟩; exact hBound n⟩
  · intro f hf T ε r hε hr
    obtain ⟨δ,hδ,hBound⟩ := exists_uniform_inverseLaguerre_test_modulus_of_finite_symmetric_core η hC f hf T hε hr
    refine ⟨δ,hδ,?_⟩
    rintro _ ⟨n,rfl⟩
    let A := pathOscillationEvent f.toContinuousMap T δ ε
    have hA : MeasurableSet A := by
      simpa only [compl_compl] using (isClosed_compl_pathOscillationEvent f.toContinuousMap T δ ε).measurableSet.compl
    change ((pathLaw (finiteMatrixSpectralPathFamily η (n+1)) (ν n)).map embedUnscaledPath).toMeasure A ≤ r
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_embedUnscaledPath hA]
    exact hBound n (ν n)

end ISDE
