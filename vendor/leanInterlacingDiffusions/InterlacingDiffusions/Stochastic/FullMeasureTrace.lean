module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Probability.HasLaw
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic

/-! Full-measure trace probability spaces with everywhere continuous data.
Provenance: pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679,
actual measure-comap/restrict identities, Brownian finite-dimensional laws,
continuous-map Borel structure and independence of measurable sigma algebras.
The sample type changes to a measurable full-measure subtype. No completion,
original-space adapted repair, live-event conditioning or wall separation is
asserted. Full-path bundles are globally measurable; their evaluations are
adapted, without claiming that a whole future path is measurable at each time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace InterlacingDiffusions.Stochastic

/-- Actual pullback of every original filtration level to the trace sample type. -/
def traceFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (G : Set Ω) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace G) where
  seq t := MeasurableSpace.comap (Subtype.val : G → Ω) (ℱ t)
  mono' _ _ h := MeasurableSpace.comap_mono (ℱ.mono h)
  le' t := MeasurableSpace.comap_mono (ℱ.le t)

@[simp] theorem traceFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (G : Set Ω) (t : ℝ≥0) :
    traceFiltration ℱ G t = MeasurableSpace.comap (Subtype.val : G → Ω) (ℱ t) := rfl

/-- The original process evaluated on the actual subtype. -/
def traceProcess {Ω : Type*} (G : Set Ω) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → G → ℝ :=
  fun t ω => X t ω

/-- Actual continuous-path bundling from pointwise continuity. -/
def continuousPathBundle {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t => X t ω)) : Ω → C(ℝ≥0, ℝ) :=
  fun ω => ⟨fun t => X t ω, hc ω⟩

theorem continuousPathBundle_measurable_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (hXa : StronglyAdapted ℱ X) :
    Measurable (continuousPathBundle X hc) ∧
      StronglyAdapted ℱ (fun t ω => continuousPathBundle X hc ω t) := by
  refine ⟨ContinuousMap.measurable_iff_eval.mpr ?_, hXa⟩
  intro t
  exact ((hXa t).mono (ℱ.le t)).measurable

/-- A measurable full set carrying any given almost-everywhere property. -/
theorem exists_measurable_full_set {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {q : Ω → Prop} (h : ∀ᵐ ω ∂P, q ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, q ω := by
  obtain ⟨N, hsub, hNm, hNP⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Nᶜ, hNm.compl, ?_, ?_⟩
  · simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using hNP
  · intro ω hω
    by_contra hn
    exact hω (hsub hn)

theorem fullMeasureTrace_inclusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (G : Set Ω) (hG : MeasurableSet G) (hfull : ∀ᵐ ω ∂P, ω ∈ G) :
    MeasurePreserving (Subtype.val : G → Ω) (P.comap Subtype.val) P :=
  ⟨measurable_subtype_coe,
    (map_comap_subtype_coe hG P).trans (Measure.restrict_eq_self_of_ae_mem hfull)⟩

theorem fullMeasureTrace_probability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Set Ω) (hG : MeasurableSet G) (hfull : ∀ᵐ ω ∂P, ω ∈ G) :
    IsProbabilityMeasure (P.comap (Subtype.val : G → Ω)) :=
  (fullMeasureTrace_inclusion P G hG hfull).hasLaw.isProbabilityMeasure

theorem traceProcess_isPreBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (G : Set Ω) (hG : MeasurableSet G) (hfull : ∀ᵐ ω ∂P, ω ∈ G) :
    IsPreBrownianReal (traceProcess G B) (P.comap (Subtype.val : G → Ω)) where
  hasLaw I := (hB.hasLaw I).comp (fullMeasureTrace_inclusion P G hG hfull).hasLaw

theorem traceProcess_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted ℱ X) (G : Set Ω) :
    StronglyAdapted (traceFiltration ℱ G) (traceProcess G X) := by
  intro t
  exact (hXa t).comp_measurable (comap_measurable (Subtype.val : G → Ω))

/-- The actual continuous path bundle on the trace is globally measurable,
while its point evaluations retain the pulled-back original adaptedness. -/
theorem traceProcess_bundle_measurable_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted ℱ X) (G : Set Ω)
    (hc : ∀ ω : G, Continuous (fun t => X t ω)) :
    Measurable (continuousPathBundle (traceProcess G X) hc) ∧
      StronglyAdapted (traceFiltration ℱ G)
        (fun t ω => continuousPathBundle (traceProcess G X) hc ω t) :=
  continuousPathBundle_measurable_adapted (traceFiltration ℱ G)
    (traceProcess G X) hc (traceProcess_stronglyAdapted ℱ hXa G)

/-- Independence pulls back under an actual measure-preserving map, with the
original ambient bounds on both sigma algebras explicit. -/
theorem independence_pullback {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    (f : Ω' → Ω) (hf : MeasurePreserving f P' P)
    (m₁ m₂ : MeasurableSpace Ω) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h : Indep m₁ m₂ P) :
    Indep (MeasurableSpace.comap f m₁) (MeasurableSpace.comap f m₂) P' := by
  let : MeasurableSpace Ω := mΩ
  apply (Indep_iff _ _ _).mpr
  intro s t hs ht
  rcases hs with ⟨A, hA, rfl⟩
  rcases ht with ⟨C, hC, rfl⟩
  calc
    P' ((f ⁻¹' A) ∩ (f ⁻¹' C)) = P (A ∩ C) := by
      rw [← preimage_inter]
      exact hf.measure_preimage ((hm₁ _ hA).inter (hm₂ _ hC)).nullMeasurableSet
    _ = P A * P C := (Indep_iff _ _ _).mp h A C hA hC
    _ = P' (f ⁻¹' A) * P' (f ⁻¹' C) := by
      rw [hf.measure_preimage (hm₁ _ hA).nullMeasurableSet,
        hf.measure_preimage (hm₂ _ hC).nullMeasurableSet]

theorem indepFun_pullback {Ω Ω' β γ : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    {P : Measure Ω} {P' : Measure Ω'}
    (f : Ω' → Ω) (hf : MeasurePreserving f P' P)
    (X : Ω → β) (Y : Ω → γ) (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y P) : IndepFun (X ∘ f) (Y ∘ f) P' := by
  rw [IndepFun_iff_Indep] at h ⊢
  simpa only [MeasurableSpace.comap_comp] using
    independence_pullback f hf _ _ hX.comap_le hY.comap_le h
set_option backward.isDefEq.respectTransparency false in
/-- A measurable full-measure trace carrying everywhere continuous Brownian
and extra data paths, all original-filtration independence contracts, and the
actual pullback probability measure. This is a weak-construction prerequisite,
not a repair on the original sample space and not a wall-admissibility theorem. -/
theorem exists_fullMeasure_brownian_trace {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (W : κ → ℝ≥0 → Ω → ℝ) (hWa : ∀ k, StronglyAdapted ℱ (W k))
    (hWc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => W k t ω)) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      IsProbabilityMeasure (P.comap (Subtype.val : G → Ω)) ∧
      MeasurePreserving (Subtype.val : G → Ω) (P.comap Subtype.val) P ∧
      (∀ i, IsBrownianReal (traceProcess G (B i)) (P.comap Subtype.val) ∧
        (∀ ω : G, Continuous (fun t => B i t ω)) ∧
        StronglyAdapted (traceFiltration ℱ G) (traceProcess G (B i))) ∧
      (∀ k, (∀ ω : G, Continuous (fun t => W k t ω)) ∧
        StronglyAdapted (traceFiltration ℱ G) (traceProcess G (W k))) ∧
      (∀ i s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω : G => B i t ω - B i s ω) inferInstance)
          (traceFiltration ℱ G s) (P.comap Subtype.val)) ∧
      (∀ i j, i ≠ j → ∀ s t, s ≤ t →
        IndepFun (fun ω : G => B i t ω - B i s ω) (fun ω : G => B j t ω - B j s ω)
          (P.comap Subtype.val)) ∧
      ∀ i j, i ≠ j → ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω : G => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance)
          (traceFiltration ℱ G s) (P.comap Subtype.val)
 := by
  classical
  have hgood : ∀ᵐ ω ∂P,
      (∀ i, Continuous (fun t => B i t ω)) ∧ ∀ k, Continuous (fun t => W k t ω) :=
    (ae_all_iff.mpr (fun i => (hB i).cont)).and (ae_all_iff.mpr hWc)
  obtain ⟨G, hG, hfull, hprops⟩ := exists_measurable_full_set hgood
  have hcB (i : ι) (ω : G) : Continuous (fun t => B i t ω) := (hprops ω ω.property).1 i
  have hcW (k : κ) (ω : G) : Continuous (fun t => W k t ω) := (hprops ω ω.property).2 k
  have hMP := fullMeasureTrace_inclusion P G hG hfull
  have hBt (i : ι) : IsBrownianReal (traceProcess G (B i))
      (P.comap (Subtype.val : G → Ω)) :=
    ⟨traceProcess_isPreBrownian (hB i).toIsPreBrownianReal G hG hfull,
      Filter.Eventually.of_forall (hcB i)⟩
  have hBm (i : ι) (t : ℝ≥0) : Measurable (B i t) := ((hBa i t).mono (ℱ.le t)).measurable
  refine ⟨G, hG, hfull, fullMeasureTrace_probability G hG hfull, hMP,
    (fun i => ⟨hBt i, hcB i, traceProcess_stronglyAdapted ℱ (hBa i) G⟩),
    (fun k => ⟨hcW k, traceProcess_stronglyAdapted ℱ (hWa k) G⟩), ?_, ?_, ?_⟩
  · intro i s t hst
    have hInc : Measurable (fun ω => B i t ω - B i s ω) := (hBm i t).sub (hBm i s)
    have h := independence_pullback (Subtype.val : G → Ω) hMP
      _ (ℱ s) hInc.comap_le (ℱ.le s) (hind i s t hst)
    simpa only [traceFiltration_apply, MeasurableSpace.comap_comp, Function.comp_def] using h
  · intro i j hij s t hst
    have hIncI : Measurable (fun ω => B i t ω - B i s ω) := (hBm i t).sub (hBm i s)
    have hIncJ : Measurable (fun ω => B j t ω - B j s ω) := (hBm j t).sub (hBm j s)
    simpa only [Function.comp_def] using indepFun_pullback (Subtype.val : G → Ω) hMP
      _ _ hIncI hIncJ (hcross i j hij s t hst)
  · intro i j hij s t hst
    have hInc : Measurable (fun ω =>
        (B i t ω - B i s ω, B j t ω - B j s ω)) :=
      ((hBm i t).sub (hBm i s)).prodMk ((hBm j t).sub (hBm j s))
    have h := independence_pullback (Subtype.val : G → Ω) hMP
      _ (ℱ s) hInc.comap_le (ℱ.le s) (hjoint i j hij s t hst)
    simpa only [traceFiltration_apply, MeasurableSpace.comap_comp, Function.comp_def] using h

end InterlacingDiffusions.Stochastic
