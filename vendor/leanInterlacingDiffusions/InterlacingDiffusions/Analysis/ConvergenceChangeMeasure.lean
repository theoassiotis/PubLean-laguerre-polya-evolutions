module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A probability-convergence input for transporting actual stochastic-integral
approximations through an absolutely continuous finite change of law.
This does not alone identify the stochastic integrals under the two laws. -/

@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace InterlacingDiffusions

/-- Sequential convergence in measure survives an absolutely continuous finite
change of measure, via almost-surely convergent further subsequences. -/
theorem tendstoInMeasure_of_absolutelyContinuous {Ω E : Type*}
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P Q : Measure Ω} [IsFiniteMeasure Q]
    {f : ℕ → Ω → E} {g : Ω → E} (hac : Q ≪ P)
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (h : TendstoInMeasure P f atTop g) : TendstoInMeasure Q f atTop g := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).mono_ac hac)).mpr
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms, hms, hac.ae_le hae⟩

end InterlacingDiffusions
