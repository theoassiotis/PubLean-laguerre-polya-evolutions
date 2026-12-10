module

public import InterlacingDiffusions.Stochastic.ItoChangeMeasure
public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import Mathlib.Topology.DenseEmbedding

/-! Actual continuous local Brownian integral agreement under an absolutely
continuous change of law preserving the Brownian input on the same filtration.
There is no deterministic integrand bound in this theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The actual canonical local integrals under the two laws agree on one
Q-full event for every time. Bounded clipped integrals are identified by their
literal left sums, and continuity supplies the common-time statement. -/
theorem continuousLocalIto_absolutelyContinuous_agreement {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} (hBP : IsBrownianReal B P) (hBQ : IsBrownianReal B Q)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hindP : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂Q, ∀ T,
      continuousLocalIto hBP ℱ hBa hindP K hKa hKc T ω =
        continuousLocalIto hBQ ℱ hBa hindQ K hKa (hac.ae_le hKc) T ω := by
  obtain ⟨_, _, IP, hIP, hcharP⟩ := continuousLocalIto_spec hBP ℱ hBa hindP K hKa hKc
  obtain ⟨_, _, IQ, hIQ, hcharQ⟩ := continuousLocalIto_spec hBQ ℱ hBa hindQ K hKa (hac.ae_le hKc)
  let Kn := fun n t ω => realAmplitudeClip n (K t ω)
  have hna (n) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => realAmplitudeClip_bound n _
  have hIT (n : ℕ) (T : ℝ≥0) : IP n T =ᵐ[Q] IQ n T := by
    obtain ⟨HP, hHP, hip⟩ := (hIP n).2.2.2.2 T
    obtain ⟨HQ, hHQ, hiq⟩ := (hIQ n).2.2.2.2 T
    exact (hac.ae_eq hip).trans
      ((itoTerminal_absolutelyContinuous_agreement hBP.toIsPreBrownianReal
        hBQ.toIsPreBrownianReal ℱ hBa hindP hindQ hac (Kn n) (hna n) (hnc n) n T
        (hnb n) HP HQ hHP hHQ).trans hiq.symm)
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hnodes : ∀ᵐ ω ∂Q, ∀ n k, IP n (u k) ω = IQ n (u k) ω :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => hIT n (u k)))
  have hIPc : ∀ᵐ ω ∂Q, ∀ n, Continuous (fun t => IP n t ω) :=
    hac.ae_le (ae_all_iff.mpr (fun n => (hIP n).2.2.1))
  have hIQc : ∀ᵐ ω ∂Q, ∀ n, Continuous (fun t => IQ n t ω) :=
    ae_all_iff.mpr (fun n => (hIQ n).2.2.1)
  have hIall : ∀ᵐ ω ∂Q, ∀ n T, IP n T ω = IQ n T ω := by
    filter_upwards [hnodes, hIPc, hIQc] with ω hn hp hq n
    have he := hu.equalizer (hp n) (hq n) (funext (hn n))
    exact fun T => congrFun he T
  filter_upwards [hac.ae_le hKc, hac.ae_le hcharP, hcharQ, hIall] with ω hk hp hq hi T
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hk.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖K s ω‖ ≤ (n : ℝ) :=
    (hC s ⟨zero_le, hs⟩).trans (Nat.le_ceil C)
  exact (hp T n hb T le_rfl).trans ((hi n T).trans (hq T n hb T le_rfl).symm)

end InterlacingDiffusions.Stochastic
