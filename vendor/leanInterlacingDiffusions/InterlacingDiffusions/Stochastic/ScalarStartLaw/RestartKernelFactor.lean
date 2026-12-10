module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelIndependence
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Topology.Sequences

/-! A measurable raw Brownian path map for the actual deterministic-start
solution, with all evaluation times represented on one full-measure event. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A real function measurable after relative completion has a genuinely
measurable modification for the raw sigma algebra, modulo the ambient measure. -/
private theorem exists_measurable_version_of_relativeCompletion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (m : MeasurableSpace Ω)
    (f : Ω → ℝ) (hf : Measurable[relativeCompletion P m] f) :
    ∃ g : Ω → ℝ, Measurable[m] g ∧ f =ᵐ[P] g := by
  have hf' : StronglyMeasurable[relativeCompletion P m] f := hf.stronglyMeasurable
  clear hf
  let : MeasurableSpace Ω := relativeCompletion P m
  induction f, hf' using StronglyMeasurable.induction' with
  | const z =>
    exact ⟨fun _ => z, measurable_const, EventuallyEq.rfl⟩
  | @pcw f g s _ _ hs hf hg =>
    classical
    obtain ⟨_, u, hu, hsu⟩ := hs
    obtain ⟨f', hf', heqf⟩ := hf
    obtain ⟨g', hg', heqg⟩ := hg
    refine ⟨u.piecewise f' g', ?_, ?_⟩
    · let : MeasurableSpace Ω := m
      exact hf'.piecewise hu hg'
    · filter_upwards [hsu, heqf, heqg] with ω hω hff hgg
      by_cases hsω : ω ∈ s
      · have huω : ω ∈ u := hω.mp hsω
        simpa only [Set.piecewise, ite_eq_left hsω, ite_eq_left huω] using hff
      · have huω : ω ∉ u := fun huω => hsω (hω.mpr huω)
        simpa only [Set.piecewise, ite_eq_right hsω, ite_eq_right huω] using hgg
  | @lim fs f _ _ ih hlim =>
    choose gs hgs hEq using ih
    refine ⟨fun ω => limUnder atTop (fun n => gs n ω), ?_, ?_⟩
    · let : MeasurableSpace Ω := m
      exact (StronglyMeasurable.limUnder fun n => (hgs n).stronglyMeasurable).measurable
    · filter_upwards [ae_all_iff.mpr hEq] with ω hω
      have hSeq : (fun n => gs n ω) = fun n => fs n ω := funext fun n => (hω n).symm
      rw [hSeq, (hlim ω).limUnder_eq]

/-- An actual deterministic-start solution admits a measurable raw-path map
of the Brownian driver. Its identity with the supplied solution holds
simultaneously for every time. -/
theorem exists_measurable_global_scalar_path_map
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ : ℝ → ℝ} {L C : ℝ≥0} (hσ : LipschitzWith L σ)
    (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) {x : ℝ}
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x) :
    ∃ F : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ), Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t, X.path t ω = F (fun s => B s ω) t := by
  let β := fun ω t => B t ω
  have hXm := global_scalar_path_measurable_brownian_completion hσ hσb X
  have hfactor (t : ℝ≥0) : ∃ f : (ℝ≥0 → ℝ) → ℝ, Measurable f ∧
      X.path t =ᵐ[P] f ∘ β := by
    have hm : Measurable[relativeCompletion P
        (MeasurableSpace.comap β inferInstance)] (X.path t) := by
      let : MeasurableSpace Ω := relativeCompletion P (MeasurableSpace.comap β inferInstance)
      exact hXm.eval (a := t)
    obtain ⟨g, hg, he⟩ := exists_measurable_version_of_relativeCompletion P
      (MeasurableSpace.comap β inferInstance) (X.path t) hm
    obtain ⟨f, hf, hfg⟩ := hg.exists_eq_measurable_comp
    exact ⟨f, hf, hfg ▸ he⟩
  let d : ℕ → ℝ≥0 := denseSeq ℝ≥0
  have hd : DenseRange d := denseRange_denseSeq ℝ≥0
  choose f hf hfe using fun n => hfactor (d n)
  have hap (t : ℝ≥0) : ∃ a : ℕ → ℕ, Tendsto (fun n => d (a n)) atTop (𝓝 t) := by
    obtain ⟨r, hr, hrt⟩ := mem_closure_iff_seq_limit.mp (hd t)
    choose a ha using hr
    exact ⟨a, (funext ha) ▸ hrt⟩
  choose a ha using hap
  let F := fun (b : ℝ≥0 → ℝ) t => limUnder atTop (fun n => f (a t n) b)
  refine ⟨F, Measurable.of_eval fun t =>
    (StronglyMeasurable.limUnder fun n => (hf (a t n)).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [ae_all_iff.mpr hfe] with ω hω t
  have hSeq : (fun n => f (a t n) (β ω)) = fun n => X.path (d (a t n)) ω :=
    funext fun n => (hω (a t n)).symm
  change X.path t ω = limUnder atTop (fun n => f (a t n) (β ω))
  rw [hSeq]
  exact (((X.continuous_path ω).tendsto t).comp (ha t)).limUnder_eq.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
