module

public import MatrixBougerol.CanonicalItoLeftSum
public import MatrixBougerol.JointInMeasureConvergence

/-! Actual canonical Itô integrals preserve joint input path laws across two
probability models. Retained real observations may have an arbitrary index
type. No SDE solution law, coefficient cap, or moment bound is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.JointInMeasureConvergence

namespace MatrixBougerol.CanonicalItoLawTransport

def jointInput {Ω ι κ : Type*} (B K : ι → ℝ≥0 → Ω → ℝ) (R : κ → Ω → ℝ)
    (ω : Ω) : (ι → ℝ≥0 → ℝ) × (ι → ℝ≥0 → ℝ) × (κ → ℝ) :=
  (fun i t => B i t ω, fun i t => K i t ω, fun r => R r ω)

noncomputable def leftObservation {ι κ : Type*}
    (x : (ι → ℝ≥0 → ℝ) × (ι → ℝ≥0 → ℝ) × (κ → ℝ)) (n : ℕ) :
    (ι × ℝ≥0) ⊕ κ → ℝ
  | .inl (i, T) => ∑ l ∈ Finset.range (n + 1), x.2.1 i (uniformItoTime T n l) *
      (x.1 i (uniformItoTime T n (l + 1)) - x.1 i (uniformItoTime T n l))
  | .inr r => x.2.2 r

theorem leftObservation_measurable {ι κ : Type*} (n : ℕ)
    (s : Finset ((ι × ℝ≥0) ⊕ κ)) :
    Measurable (fun x : (ι → ℝ≥0 → ℝ) × (ι → ℝ≥0 → ℝ) × (κ → ℝ) =>
      s.restrict (leftObservation x n)) := by
  have hB (i : ι) (t : ℝ≥0) : Measurable
      (fun x : (ι → ℝ≥0 → ℝ) × (ι → ℝ≥0 → ℝ) × (κ → ℝ) => x.1 i t) :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_fst)
  have hK (i : ι) (t : ℝ≥0) : Measurable
      (fun x : (ι → ℝ≥0 → ℝ) × (ι → ℝ≥0 → ℝ) × (κ → ℝ) => x.2.1 i t) :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))
  apply Measurable.of_eval
  intro z
  rcases z with ⟨z, hz⟩
  rcases z with ⟨i, T⟩ | r
  · change Measurable (fun x : (ι → ℝ≥0 → ℝ) × (ι → ℝ≥0 → ℝ) × (κ → ℝ) =>
      ∑ l ∈ Finset.range (n + 1), x.2.1 i (uniformItoTime T n l) *
        (x.1 i (uniformItoTime T n (l + 1)) - x.1 i (uniformItoTime T n l)))
    exact Finset.measurable_sum _ fun l _ =>
      (hK i _).mul ((hB i _).sub (hB i _))
  · exact (measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ}

noncomputable def itoObservation (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted ℱ (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω)) (R : κ → Ω → ℝ)
    (z : (ι × ℝ≥0) ⊕ κ) (ω : Ω) : ℝ :=
  match z with
  | .inl (i, T) => continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i) T ω
  | .inr r => R r ω

theorem finite_observation_tendstoInMeasure (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted ℱ (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω))
    (R : κ → Ω → ℝ) (hR : ∀ r, AEStronglyMeasurable (R r) P)
    (s : Finset ((ι × ℝ≥0) ⊕ κ)) :
    TendstoInMeasure P (fun n ω => s.restrict (leftObservation (jointInput B K R ω) n))
      atTop (fun ω => s.restrict (fun z => itoObservation hB ℱ hBa hind K hKa hKc R z ω)) := by
  apply finite_pi_tendstoInMeasure
  · intro z n
    rcases z with ⟨z, hz⟩
    rcases z with ⟨i, T⟩ | r
    · exact (randomLeftSum_measurable ℱ (hBa i) (K i) (hKa i) T n).aestronglyMeasurable
    · exact hR r
  · intro z
    rcases z with ⟨z, hz⟩
    rcases z with ⟨i, T⟩ | r
    · exact continuousLocalIto_leftSum_tendstoInMeasure (hB i) ℱ (hBa i) (hind i)
        (K i) (hKa i) (hKc i) T
    · exact tendstoInMeasure_of_tendsto_ae (fun _ => hR r)
        (Eventually.of_forall fun _ => tendsto_const_nhds)

theorem itoObservation_aemeasurable (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted ℱ (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω))
    (R : κ → Ω → ℝ) (hR : AEMeasurable (fun ω r => R r ω) P) :
    AEMeasurable (fun ω => fun z => itoObservation hB ℱ hBa hind K hKa hKc R z ω) P := by
  have hI : Measurable (fun ω (z : ι × ℝ≥0) =>
      continuousLocalIto (hB z.1) ℱ (hBa z.1) (hind z.1)
        (K z.1) (hKa z.1) (hKc z.1) z.2 ω) := by
    apply Measurable.of_eval
    intro z
    exact (((continuousLocalIto_spec (hB z.1) ℱ (hBa z.1) (hind z.1)
      (K z.1) (hKa z.1) (hKc z.1)).1 z.2).mono (ℱ.le z.2)).measurable
  have hm : Measurable (fun x : ((ι × ℝ≥0) → ℝ) × (κ → ℝ) =>
      fun z : (ι × ℝ≥0) ⊕ κ => Sum.elim x.1 x.2 z) := by
    apply Measurable.of_eval
    intro z
    cases z with
    | inl z => exact (measurable_pi_apply z).comp measurable_fst
    | inr z => exact (measurable_pi_apply z).comp measurable_snd
  convert! hm.comp_aemeasurable (hI.aemeasurable.prodMk hR) using 1
  funext ω z
  cases z <;> rfl

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {C : ι → ℝ≥0 → Ω' → ℝ}

theorem continuousLocalIto_joint_finite_identDistrib
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hC : ∀ i, IsBrownianReal (C i) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ i, StronglyAdapted 𝒢 (C i))
    (hinc : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω - C i s ω) inferInstance) (𝒢 s) Q)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted ℱ (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω))
    (L : ι → ℝ≥0 → Ω' → ℝ) (hLa : ∀ i, StronglyAdapted 𝒢 (L i))
    (hLc : ∀ i, ∀ᵐ ω ∂Q, Continuous (fun t => L i t ω))
    (R : κ → Ω → ℝ) (S : κ → Ω' → ℝ)
    (hinput : IdentDistrib (jointInput B K R) (jointInput C L S) P Q)
    (s : Finset ((ι × ℝ≥0) ⊕ κ)) :
    IdentDistrib (fun ω => s.restrict (fun z => itoObservation hB ℱ hBa hind K hKa hKc R z ω))
      (fun ω => s.restrict (fun z => itoObservation hC 𝒢 hCa hinc L hLa hLc S z ω)) P Q := by
  have hR (r) : AEMeasurable (R r) P :=
    ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)).comp_aemeasurable
      hinput.aemeasurable_fst
  have hS (r) : AEMeasurable (S r) Q :=
    ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)).comp_aemeasurable
      hinput.aemeasurable_snd
  exact IdentDistribInMeasureLimit.identDistrib_of_tendstoInMeasure _ _ _ _
    (fun n => hinput.comp (leftObservation_measurable n s))
    (finite_observation_tendstoInMeasure hB ℱ hBa hind K hKa hKc R
      (fun r => (hR r).aestronglyMeasurable) s)
    (finite_observation_tendstoInMeasure hC 𝒢 hCa hinc L hLa hLc S
      (fun r => (hS r).aestronglyMeasurable) s)

theorem continuousLocalIto_joint_path_identDistrib
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hC : ∀ i, IsBrownianReal (C i) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ i, StronglyAdapted 𝒢 (C i))
    (hinc : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω - C i s ω) inferInstance) (𝒢 s) Q)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted ℱ (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω))
    (L : ι → ℝ≥0 → Ω' → ℝ) (hLa : ∀ i, StronglyAdapted 𝒢 (L i))
    (hLc : ∀ i, ∀ᵐ ω ∂Q, Continuous (fun t => L i t ω))
    (R : κ → Ω → ℝ) (S : κ → Ω' → ℝ)
    (hinput : IdentDistrib (jointInput B K R) (jointInput C L S) P Q) :
    IdentDistrib (fun ω => fun z => itoObservation hB ℱ hBa hind K hKa hKc R z ω)
      (fun ω => fun z => itoObservation hC 𝒢 hCa hinc L hLa hLc S z ω) P Q := by
  have hR : AEMeasurable (fun ω r => R r ω) P :=
    (measurable_snd.comp measurable_snd).comp_aemeasurable hinput.aemeasurable_fst
  have hS : AEMeasurable (fun ω r => S r ω) Q :=
    (measurable_snd.comp measurable_snd).comp_aemeasurable hinput.aemeasurable_snd
  exact identDistrib_of_finite_restrictions _ _
    (itoObservation_aemeasurable hB ℱ hBa hind K hKa hKc R hR)
    (itoObservation_aemeasurable hC 𝒢 hCa hinc L hLa hLc S hS)
    (continuousLocalIto_joint_finite_identDistrib hB ℱ hBa hind hC 𝒢 hCa hinc
      K hKa hKc L hLa hLc R S hinput)

end MatrixBougerol.CanonicalItoLawTransport
