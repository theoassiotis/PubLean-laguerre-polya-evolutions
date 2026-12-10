module

public import LaguerrePolyaEvolutions.AveragedDuality
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Continuity and differentiation of the test-event averages in (48)–(49).
Probabilistic estimates enter the statements solely as local integrable envelopes. -/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Interval Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The averaged profile and its generator and spatial jets are jointly continuous whenever
there is one integrable bound for the paths on the indicated compact time-parameter window. -/
theorem continuousOn_averagedObservation {Ω S D V : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [PseudoMetrizableSpace S] [TopologicalSpace D] [FirstCountableTopology D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {P : Measure Ω} {X : Ω → C(Time, S)} (hX : Measurable X)
    {G : S → D → V} {K : Set D}
    (hG : ContinuousOn (Function.uncurry G) (univ ×ˢ K))
    (r T : Time) {C : Ω → ℝ} (hC : Integrable C P)
    (hbound : ∀ᵐ ω ∂P, ∀ q ≤ T, ∀ v ∈ K, ‖G (X ω (r + q)) v‖ ≤ C ω) :
    ContinuousOn (fun p : Time × D => ∫ ω, G (X ω (r + p.1)) p.2 ∂P)
      (Icc (0 : Time) T ×ˢ K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_of_dominated (bound := C)
  · intro p
    have hGc : Continuous (fun x => G x p.1.2) := by
      rw [← continuousOn_univ]
      exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ x, p.2.2⟩)
    exact (hGc.measurable.comp ((ContinuousMap.measurable_eval (r + p.1.1)).comp hX)).aestronglyMeasurable
  · intro p
    exact hbound.mono fun ω hω => hω p.1.1 p.2.1.2 p.1.2 p.2.2
  · exact hC
  · apply Eventually.of_forall
    intro ω
    let f (p : ↑(Icc (0 : Time) T ×ˢ K)) := (X ω (r + p.1.1), p.1.2)
    have hf : Continuous f :=
      ((X ω).continuous.comp (continuous_const.add (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val)
    let f' (p : ↑(Icc (0 : Time) T ×ˢ K)) : ↑((univ : Set S) ×ˢ K) :=
      ⟨f p, mem_univ _, p.2.2⟩
    exact (continuousOn_iff_continuous_domRestrict.mp hG).comp (hf.subtype_mk _ : Continuous f')

/-- The time derivative in (49), from the averaged integral identity (48) and continuity
of its averaged integrand. It is asserted in the interior of the time window. -/
theorem hasDerivAt_of_averagedIntervalIdentity {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F G : ℝ → V}
    {a b t : ℝ} (hat : a < t) (htb : t < b) (hG : ContinuousOn G (Icc a b))
    (heq : ∀ q ∈ Icc a b, F q = F a + ∫ s in a..q, G s) :
    HasDerivAt F (G t) t := by
  have hn : Icc a b ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds hat htb) Ioo_subset_Icc_self
  have hGcont : ContinuousAt G t := (hG t ⟨hat.le, htb.le⟩).continuousAt hn
  have hGi : IntervalIntegrable G volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hat.le]
    exact hG.mono (Icc_subset_Icc_right htb.le)
  have hD := intervalIntegral.integral_hasDerivAt_right hGi
    (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
      (hG.mono Ioo_subset_Icc_self) t ⟨hat, htb⟩) hGcont
  apply (hD.const_add (F a)).congr_of_eventuallyEq
  filter_upwards [hn] with q hq
  exact heq q hq

/-- Both spatial derivatives pass through the test-event integral. The same envelope
can bound the first and second pathwise derivative on a common neighbourhood. -/
theorem hasSpatialJets_average_of_envelope {Ω V D : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {P : Measure Ω} {x : D} {s : Set D} (hs : s ∈ 𝓝 x)
    {H : D → Ω → V} {H₁ : D → Ω → D →L[ℝ] V}
    {H₂ : D → Ω → D →L[ℝ] (D →L[ℝ] V)}
    (hH : ∀ y, AEStronglyMeasurable (H y) P)
    (hH₁ : ∀ y, AEStronglyMeasurable (H₁ y) P)
    (hH₂ : AEStronglyMeasurable (H₂ x) P)
    (hHi : Integrable (H x) P) {C : Ω → ℝ} (hCi : Integrable C P)
    (hC : ∀ᵐ ω ∂P, ∀ y ∈ s, ‖H₁ y ω‖ ≤ C ω ∧ ‖H₂ y ω‖ ≤ C ω)
    (hD : ∀ᵐ ω ∂P, ∀ y ∈ s,
      HasFDerivAt (fun u => H u ω) (H₁ y ω) y ∧
        HasFDerivAt (fun u => H₁ u ω) (H₂ y ω) y) :
    HasFDerivAt (fun u => ∫ ω, H u ω ∂P) (∫ ω, H₁ x ω ∂P) x ∧
      HasFDerivAt (fun u => ∫ ω, H₁ u ω ∂P) (∫ ω, H₂ x ω ∂P) x := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hH₁i : Integrable (H₁ x) P :=
    hCi.mono' (hH₁ x) (hC.mono fun ω hω => (hω x hx).1)
  exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Eventually.of_forall hH)
    hHi (hH₁ x) (hC.mono fun ω hω y hy => (hω y hy).1) hCi
    (hD.mono fun ω hω y hy => (hω y hy).1),
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Eventually.of_forall hH₁)
      hH₁i hH₂ (hC.mono fun ω hω y hy => (hω y hy).2) hCi
      (hD.mono fun ω hω y hy => (hω y hy).2)⟩

end LaguerrePolyaEvolutions
