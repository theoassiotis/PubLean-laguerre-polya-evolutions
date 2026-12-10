module

public import MatrixBougerol.MultiplicativeRestart
public import MatrixBougerol.MultiplicativeRestartNatural
public import MatrixBougerol.ContinuousAdaptedPrimitive

/-! Prefix uniqueness for genuine source multiplicative SDEs. Global
canonical proxies, not constant-after-horizon alleged solutions, permit
the unrestricted product rule and actual local-integral prefix locality. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationIto
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.DeterministicExponentialIto

namespace MatrixBougerol.MultiplicativePrefixUniqueness

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

section Proxy

variable {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
  (ν : ℝ) (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
  (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))

noncomputable def forwardCoefficient (j : n × n × Bool) : ℝ≥0 → Ω → Matrix n n ℂ :=
  fun t ω => forwardDiffusion j (X t ω)

include hXa in
theorem forwardCoefficient_adapted (j : n × n × Bool) :
    StronglyAdapted ℱ (forwardCoefficient X j) :=
  fun t => (continuous_forwardDiffusion j).comp_stronglyMeasurable (hXa t)

include hXc in
omit [IsProbabilityMeasure P] in
theorem forwardCoefficient_continuous (j : n × n × Bool) :
    ∀ᵐ ω ∂P, Continuous (fun t => forwardCoefficient X j t ω) :=
  hXc.mono fun _ hc => (continuous_forwardDiffusion j).comp hc

/-- Literal global canonical proxy driven by the original continuous X. -/
noncomputable def canonicalProxy : ℝ≥0 → Ω → Matrix n n ℂ :=
  fun t ω => matrixOfCoordinates fun c =>
    coordinatesOfMatrix (1 : Matrix n n ℂ) c +
      adaptedTimePrimitive (matrixEntryCoordinate (fun t ω => ν • X t ω) c.2.2 c.1 c.2.1) t ω +
      coordinateItoSum hB ℱ hBa hind (forwardCoefficient X)
        (forwardCoefficient_adapted ℱ X hXa) (forwardCoefficient_continuous X hXc) c.2.2 c.1 c.2.1 t ω

theorem proxy_spec :
    let Q := canonicalProxy hB ℱ hBa hind ν X hXa hXc
    ∃ _hQa : StronglyAdapted ℱ Q,
    ∃ _hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω),
      (Q 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i k S, (fun ω => matrixEntryCoordinate Q r i k S ω -
        matrixEntryCoordinate Q r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
          matrixEntryCoordinate (fun t ω => ν • X t ω) r i k u.toNNReal ω) =ᵐ[P]
        coordinateItoSum hB ℱ hBa hind (forwardCoefficient X)
          (forwardCoefficient_adapted ℱ X hXa) (forwardCoefficient_continuous X hXc) r i k S) := by
  let D := fun r i k => matrixEntryCoordinate (fun t ω => ν • X t ω) r i k
  have hDa r i k : StronglyAdapted ℱ (D r i k) :=
    matrixEntryCoordinate_adapted ℱ _ (fun t => (hXa t).const_smul ν) r i k
  have hDc r i k : ∀ᵐ ω ∂P, Continuous (fun t => D r i k t ω) :=
    matrixEntryCoordinate_continuous _ (hXc.mono fun _ hc => hc.const_smul ν) r i k
  let I := fun j r i k => continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (forwardCoefficient X j) r i k)
    (matrixEntryCoordinate_adapted ℱ _ (forwardCoefficient_adapted ℱ X hXa j) r i k)
    (matrixEntryCoordinate_continuous _ (forwardCoefficient_continuous X hXc j) r i k)
  have hIa j r i k : StronglyAdapted ℱ (I j r i k) := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) _ _ _).1
  have hIc j r i k : ∀ᵐ ω ∂P, Continuous (fun t => I j r i k t ω) :=
    (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) _ _ _).2.1
  have hI0 j r i k : I j r i k 0 =ᵐ[P] 0 := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) _ _ _
  have hPa r i k := adaptedTimePrimitive_stronglyAdapted ℱ (D r i k) (hDa r i k)
  have hPc r i k := (adaptedTimePrimitive_spec P (D r i k) (hDc r i k)).2
  have hPi r i k := (adaptedTimePrimitive_spec P (D r i k) (hDc r i k)).1
  let V := fun t ω (c : n × n × Bool) => coordinatesOfMatrix (1 : Matrix n n ℂ) c +
    adaptedTimePrimitive (D c.2.2 c.1 c.2.1) t ω + ∑ j, I j c.2.2 c.1 c.2.1 t ω
  have hVa : StronglyAdapted ℱ V := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun c =>
      ((stronglyMeasurable_const.add (hPa c.2.2 c.1 c.2.1 t)).add
        (Finset.stronglyMeasurable_fun_sum _ fun j _ => hIa j c.2.2 c.1 c.2.1 t)).measurable
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hIc j r i),
      ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hPc r i)] with ω hi hp
    exact continuous_pi fun c => (continuous_const.add (hp c.2.2 c.1 c.2.1)).add
      (continuous_finsetSum _ fun j _ => hi j c.2.2 c.1 c.2.1)
  let Q := canonicalProxy hB ℱ hBa hind ν X hXa hXc
  have hQa : StronglyAdapted ℱ Q := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hVa t)
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := hVc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc
  have hQ0 : Q 0 =ᵐ[P] fun _ => 1 := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hI0 j r i)] with ω hi
    apply Matrix.ext
    intro i k
    have hiz r : (∑ j, I j r i k 0 ω)=0 := Finset.sum_eq_zero fun j _ => hi j r i k
    apply Complex.ext
    · change coordinatesOfMatrix (1 : Matrix n n ℂ) (i,k,false) + adaptedTimePrimitive (D false i k) 0 ω +
        ∑ j, I j false i k 0 ω = ((1 : Matrix n n ℂ) i k).re
      rw [adaptedTimePrimitive_zero, hiz false]
      simp only [Pi.zero_apply, add_zero]
      rfl
    · change coordinatesOfMatrix (1 : Matrix n n ℂ) (i,k,true) + adaptedTimePrimitive (D true i k) 0 ω +
        ∑ j, I j true i k 0 ω = ((1 : Matrix n n ℂ) i k).im
      rw [adaptedTimePrimitive_zero, hiz true]
      simp only [Pi.zero_apply, add_zero]
      rfl
  refine ⟨hQa,hQc,hQ0,?_⟩
  intro r i k S
  filter_upwards [hQ0,hPi r i k] with ω hzero hp
  have he (t : ℝ≥0) : matrixEntryCoordinate Q r i k t ω =
      coordinatesOfMatrix (1 : Matrix n n ℂ) (i,k,r) + adaptedTimePrimitive (D r i k) t ω +
        coordinateItoSum hB ℱ hBa hind (forwardCoefficient X)
          (forwardCoefficient_adapted ℱ X hXa) (forwardCoefficient_continuous X hXc) r i k t ω := by cases r <;> rfl
  rw [he S, hp S]
  have hzero' : matrixEntryCoordinate Q r i k 0 ω=coordinatesOfMatrix (1 : Matrix n n ℂ) (i,k,r) := by
    have h := congrArg (fun A : Matrix n n ℂ => coordinatesOfMatrix A (i,k,r)) hzero
    cases r <;> exact h
  rw [hzero']
  change _ + (∫ u in Ioc (0 : ℝ) (S : ℝ), D r i k u.toNNReal ω) + _ - _ - _ = _
  ring

theorem proxy_eq_on_prefix (T : ℝ≥0) (hX0 : X 0 =ᵐ[P] fun _ => 1)
    (hXI : ∀ r i k S, S ≤ T → (fun ω => matrixEntryCoordinate X r i k S ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => ν • X t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion X hXa hXc r i k S) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → canonicalProxy hB ℱ hBa hind ν X hXa hXc t ω=X t ω := by
  let Q := canonicalProxy hB ℱ hBa hind ν X hXa hXc
  obtain ⟨hQa,hQc,hQ0,hQI⟩ := proxy_spec hB ℱ hBa hind ν X hXa hXc
  have he (t : ℝ≥0) (ht : t ≤ T) : Q t =ᵐ[P] X t := by
    filter_upwards [hQ0,hX0,ae_all_iff.mpr fun r => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun k => hQI r i k t,
      ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => hXI r i k t ht]
      with ω hq0 hx0 hq hx
    have hc r i k : matrixEntryCoordinate Q r i k t ω=matrixEntryCoordinate X r i k t ω := by
      have hq := hq r i k
      have hx := hx r i k
      change matrixEntryCoordinate X r i k t ω-matrixEntryCoordinate X r i k 0 ω-_ =
        coordinateItoSum hB ℱ hBa hind (forwardCoefficient X)
          (forwardCoefficient_adapted ℱ X hXa) (forwardCoefficient_continuous X hXc) r i k t ω at hx
      have hqz : matrixEntryCoordinate Q r i k 0 ω=coordinatesOfMatrix (1 : Matrix n n ℂ) (i,k,r) := by
        have h := congrArg (fun A : Matrix n n ℂ => coordinatesOfMatrix A (i,k,r)) hq0
        cases r <;> exact h
      have hxz : matrixEntryCoordinate X r i k 0 ω=coordinatesOfMatrix (1 : Matrix n n ℂ) (i,k,r) := by
        have h := congrArg (fun A : Matrix n n ℂ => coordinatesOfMatrix A (i,k,r)) hx0
        cases r <;> exact h
      rw [hqz] at hq
      rw [hxz] at hx
      linarith only [hq,hx]
    apply Matrix.ext
    intro i k
    exact Complex.ext (hc false i k) (hc true i k)
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hu := TopologicalSpace.denseRange_denseSeq ℝ≥0
  filter_upwards [hQc,hXc,ae_all_iff.mpr fun k => he (min (u k) T) (min_le_right _ _)] with ω hq hx he
  have hcap : Continuous (fun t : ℝ≥0 => min t T) := continuous_id.min continuous_const
  have hall := hu.equalizer (hq.comp hcap) (hx.comp hcap) (funext fun k => he k)
  intro t ht
  simpa only [Function.comp_def,min_eq_left ht] using congrFun hall t

end Proxy

omit [DecidableEq n] in
theorem prefix_constant_of_zero_coefficients
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (Z A : ℝ≥0 → Ω → Matrix n n ℂ) (σ : (n × n × Bool) → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) (T : ℝ≥0)
    (hA0 : ∀ᵐ ω ∂P, ∀ t, t ≤ T → A t ω=0)
    (hσ0 : ∀ᵐ ω ∂P, ∀ t, t ≤ T → ∀ j, σ j t ω=0)
    (hZI : ∀ᵐ ω ∂P, ∀ S r i k,
      matrixEntryCoordinate Z r i k S ω-matrixEntryCoordinate Z r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate A r i k u.toNNReal ω) +
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k S ω) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → Z t ω=Z 0 ω := by
  let O : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hOa : StronglyAdapted ℱ O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := Eventually.of_forall fun _ => continuous_const
  have hl j r i k := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (σ j) r i k) O
    (matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k) hOa
    (matrixEntryCoordinate_continuous _ (hσc j) r i k) hOc
  have hz j := continuousLocalIto_of_zero (hB j) ℱ (hBa j) (hind j) O hOa hOc (fun _ _ => rfl)
  filter_upwards [hZI,hA0,hσ0,ae_all_iff.mpr fun j => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hl j r i),ae_all_iff.mpr hz] with ω he ha hs hl hz
  intro t ht
  have hc r i k : matrixEntryCoordinate Z r i k t ω=matrixEntryCoordinate Z r i k 0 ω := by
    have hd : (∫ u in Ioc (0 : ℝ) (t : ℝ), matrixEntryCoordinate A r i k u.toNNReal ω)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h := ha u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans ht)
      change (if r then (A u.toNNReal ω i k).im else (A u.toNNReal ω i k).re)=0
      rw [h]
      cases r <;> rfl
    have hn : coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k t ω=0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h := hl j r i k T (fun u hu => by
        have h := hs u hu j
        change (if r then (σ j u ω i k).im else (σ j u ω i k).re)=0
        rw [h]
        cases r <;> rfl) t ht
      exact h.trans (hz j t)
    have h := he t r i k
    rw [hd,hn] at h
    linarith only [h]
  apply Matrix.ext
  intro i k
  exact Complex.ext (hc false i k) (hc true i k)

section PrefixProduct

variable {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
theorem exists_common_inverse (ν : ℝ) :
    ∃ K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hKa : StronglyAdapted ℱ K,
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      (K 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω -
        matrixEntryCoordinate K r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
          matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue B hB ℱ hBa hind inverseDiffusion continuous_inverseDiffusion K hKa hKc r i k S) := by
  obtain ⟨Z,hZa,hZc,hZ0,hZI,_⟩ :=
    MultiplicativeProcessConstruction.exists_joint_multiplicative_solution B hB ℱ hBa hind hcross hjoint ν
  let ZK := fun t ω => Z t ω false
  have hZKa : StronglyAdapted ℱ ZK := fun t => (continuous_apply false).comp_stronglyMeasurable (hZa t)
  have hZKc : ∀ᵐ ω ∂P, Continuous (fun t => ZK t ω) := hZc.mono fun _ hc => (continuous_apply false).comp hc
  let K := fun t ω => matrixOfCoordinates (ZK t ω)
  have hKa : StronglyAdapted ℱ K := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZKa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := hZKc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc
  refine ⟨K,hKa,hKc,hZ0.mono (fun _ h => h false),?_⟩
  apply JointSourceMatrices.matrix_residual_of_coordinates B hB ℱ hBa hind inverseDiffusion
    continuous_inverseDiffusion inverseDiffusionCoordinates
    (fun a c => (continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous)
    matrixOfCoordinates_inverseDiffusion (-ν) ZK hZKa hZKc
  intro c S
  simpa only [jointDriftCoordinates,jointDiffusionCoordinates,Bool.false_eq_true,↓reduceIte] using hZI false c S

include hcross hjoint in
theorem prefix_product_eq_one (ν : ℝ) (T : ℝ≥0)
    (X K : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X) (hKa : StronglyAdapted ℱ K)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => 1) (hK0 : K 0 =ᵐ[P] fun _ => 1)
    (hXI : ∀ r i k S, S ≤ T → (fun ω => matrixEntryCoordinate X r i k S ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => ν • X t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion X hXa hXc r i k S)
    (hKI : ∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω -
      matrixEntryCoordinate K r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind inverseDiffusion continuous_inverseDiffusion K hKa hKc r i k S) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → X t ω*K t ω=1 := by
  let Q := canonicalProxy hB ℱ hBa hind ν X hXa hXc
  obtain ⟨hQa,hQc,hQ0,hQI⟩ := proxy_spec hB ℱ hBa hind ν X hXa hXc
  change Q 0 =ᵐ[P] (fun _ => 1) at hQ0
  have hQX : ∀ᵐ ω ∂P, ∀ t, t ≤ T → Q t ω=X t ω :=
    proxy_eq_on_prefix hB ℱ hBa hind ν X hXa hXc T hX0 hXI
  let σ := forwardCoefficient X
  let τ := fun j t ω => inverseDiffusion j (K t ω)
  have hσa := forwardCoefficient_adapted ℱ X hXa
  have hσc := forwardCoefficient_continuous X hXc
  have hτa j : StronglyAdapted ℱ (τ j) := fun t => (continuous_inverseDiffusion j).comp_stronglyMeasurable (hKa t)
  have hτc j : ∀ᵐ ω ∂P, Continuous (fun t => τ j t ω) := hKc.mono fun _ hc => (continuous_inverseDiffusion j).comp hc
  have hKres r i k S : (fun ω => matrixEntryCoordinate K r i k S ω -
      matrixEntryCoordinate K r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind τ hτa hτc r i k S := hKI r i k S
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => ν • X t ω) := hXc.mono fun _ hc => hc.const_smul ν
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => (-ν) • K t ω) := hKc.mono fun _ hc => hc.const_smul (-ν)
  let A := fun t ω => Q t ω*((-ν) • K t ω)+(ν • X t ω)*K t ω+∑ j, σ j t ω*τ j t ω
  let ζ := fun j t ω => Q t ω*τ j t ω+σ j t ω*K t ω
  have hζa j : StronglyAdapted ℱ (ζ j) := fun t => ((hQa t).mul (hτa j t)).add ((hσa j t).mul (hKa t))
  have hζc j : ∀ᵐ ω ∂P, Continuous (fun t => ζ j t ω) := by
    filter_upwards [hQc,hKc,hσc j,hτc j] with ω hq hk hs ht
    exact (hq.mul ht).add (hs.mul hk)
  have hp := matrix_product_sde B hB ℱ hBa hind hcross hjoint Q (fun t ω => ν • X t ω)
    K (fun t ω => (-ν) • K t ω) hQa hKa hQc hKc hac hbc σ τ hσa hτa hσc hτc hQI hKres
  have hquad (t : ℝ≥0) (ω : Ω) : (∑ j, σ j t ω*τ j t ω)=0 := by
    have h := joint_quadratic_cancellation (X t ω) (K t ω)
    exact_mod_cast h
  have hA0 : ∀ᵐ ω ∂P, ∀ t, t ≤ T → A t ω=0 := by
    filter_upwards [hQX] with ω hq t ht
    dsimp only [A]
    rw [hq t ht,hquad]
    simp only [neg_smul,mul_neg,Matrix.mul_smul,Matrix.smul_mul,neg_add_cancel,add_zero]
  have hζ0 : ∀ᵐ ω ∂P, ∀ t, t ≤ T → ∀ j, ζ j t ω=0 := by
    filter_upwards [hQX] with ω hq t ht j
    dsimp only [ζ]
    rw [hq t ht]
    simp [σ,τ,forwardCoefficient,forwardDiffusion,inverseDiffusion,Matrix.mul_assoc]
  have hc := prefix_constant_of_zero_coefficients hB ℱ hBa hind
    (fun t ω => Q t ω*K t ω) A ζ hζa hζc T hA0 hζ0 hp
  filter_upwards [hc,hQX,hQ0,hK0] with ω hc hq hq0 hk0
  intro t ht
  rw [← hq t ht,hc t ht,hq0,hk0,one_mul]

include hcross hjoint in
theorem multiplicative_prefix_pathwise_unique (ν : ℝ) (T : ℝ≥0)
    (X Y : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => 1) (hY0 : Y 0 =ᵐ[P] fun _ => 1)
    (hXI : ∀ r i k S, S ≤ T → (fun ω => matrixEntryCoordinate X r i k S ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => ν • X t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion X hXa hXc r i k S)
    (hYI : ∀ r i k S, S ≤ T → (fun ω => matrixEntryCoordinate Y r i k S ω -
      matrixEntryCoordinate Y r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => ν • Y t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion Y hYa hYc r i k S) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → X t ω=Y t ω := by
  obtain ⟨K,hKa,hKc,hK0,hKI⟩ := exists_common_inverse hB ℱ hBa hind hcross hjoint ν
  have hx := prefix_product_eq_one hB ℱ hBa hind hcross hjoint ν T X K hXa hKa hXc hKc hX0 hK0 hXI hKI
  have hy := prefix_product_eq_one hB ℱ hBa hind hcross hjoint ν T Y K hYa hKa hYc hKc hY0 hK0 hYI hKI
  filter_upwards [hx,hy] with ω hx hy
  intro t ht
  exact Matrix.left_inv_eq_left_inv (hx t ht) (hy t ht)

end PrefixProduct

end MatrixBougerol.MultiplicativePrefixUniqueness
