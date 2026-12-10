module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzGlobalExistence
public import MatrixBougerol.CanonicalItoLawTransport
public import MatrixBougerol.PicardLawTransportMaps

/-! Law transport of one genuine reflected Picard step at fixed walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
open MatrixBougerol.CanonicalItoLawTransport MatrixBougerol.PicardLawTransportMaps

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The genuine fixed-wall data of a continuous driving path. The
incompatible-input branch merely makes the map total. -/
def fixedWallReflectionData (l u : ℝ) (hlu : l < u)
    (f : C(ℝ≥0,ℝ)) : GlobalData :=
  if h : f 0 ∈ Icc l u then
    ⟨(f,(ContinuousMap.const _ l,ContinuousMap.const _ u)),fun _ => hlu,h.1,h.2⟩
  else
    ⟨(ContinuousMap.const _ l,(ContinuousMap.const _ l,ContinuousMap.const _ u)),
      fun _ => hlu,le_rfl,hlu.le⟩

theorem measurable_fixedWallReflectionData (l u : ℝ) (hlu : l < u) :
    Measurable (fixedWallReflectionData l u hlu) := by
  classical
  let S := (fun f : C(ℝ≥0,ℝ) => f 0) ⁻¹' Icc l u
  have hm : MeasurableSet S :=
    (ContinuousMap.measurable_eval 0) measurableSet_Icc
  let p : S → GlobalData := fun f =>
    ⟨(f.val,(ContinuousMap.const _ l,ContinuousMap.const _ u)),fun _ => hlu,f.property.1,f.property.2⟩
  let q : GlobalData :=
    ⟨(ContinuousMap.const _ l,(ContinuousMap.const _ l,ContinuousMap.const _ u)),
      fun _ => hlu,le_rfl,hlu.le⟩
  have hp : Measurable p := (measurable_subtype_coe.prodMk measurable_const).subtype_mk
  convert hp.dite (g := fun _ => q) measurable_const hm using 1
  funext f
  by_cases h : f 0 ∈ Icc l u <;> simp [fixedWallReflectionData,S,p,q,h]

/-- Admissible data with fixed walls are recovered from the actual input. -/
theorem fixedWallReflectionData_eq_of_walls (D : GlobalData) (l u : ℝ) (hlu : l < u)
    (hl : D.lower = ContinuousMap.const _ l) (hu : D.upper = ContinuousMap.const _ u) :
    fixedWallReflectionData l u hlu D.input = D := by
  have h : D.input 0 ∈ Icc l u := by
    have a : D.lower 0 ≤ D.input 0 := D.property.2.1
    have b : D.input 0 ≤ D.upper 0 := D.property.2.2
    exact ⟨by simpa only [hl,ContinuousMap.const_apply] using a,
      by simpa only [hu,ContinuousMap.const_apply] using b⟩
  rw [fixedWallReflectionData, dite_eq_left h]
  apply Subtype.ext
  change (D.input,(ContinuousMap.const _ l,ContinuousMap.const _ u)) =
    (D.input,(D.lower,D.upper))
  rw [hl,hu]

private theorem continuousInput_raw_comap :
    MeasurableSpace.comap (fun w : C(ℝ≥0,ℝ) => fun t : ℝ≥0 => w t) inferInstance =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
  let F := fun w : C(ℝ≥0,ℝ) => fun t : ℝ≥0 => w t
  have hF : Measurable F := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  apply le_antisymm hF.comap_le
  let m := MeasurableSpace.comap F inferInstance
  have hFm : Measurable[m] F := Measurable.of_comap_le le_rfl
  have hi : @Measurable (ContinuousMap ℝ≥0 ℝ) (ContinuousMap ℝ≥0 ℝ)
      m ContinuousMap.measurableSpace id := by
    let : MeasurableSpace (ContinuousMap ℝ≥0 ℝ) := m
    exact ContinuousMap.measurable_iff_eval.mpr fun t => (measurable_pi_apply t).comp hFm
  simpa only [MeasurableSpace.comap_id] using hi.comap_le

/-- The ordinary path-coordinate observations of a continuous input
determine its joint law with arbitrary additional measurable data. -/
theorem identDistrib_continuousInput_of_raw
    {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ω'}
    {A : Ω → E} {A' : Ω' → E} {D : Ω → C(ℝ≥0,ℝ)} {D' : Ω' → C(ℝ≥0,ℝ)}
    (hA : Measurable A) (hA' : Measurable A') (hD : Measurable D) (hD' : Measurable D')
    (h : IdentDistrib (fun ω => (A ω,(fun t => D ω t)))
      (fun ω => (A' ω,(fun t => D' ω t))) P Q) :
    IdentDistrib (fun ω => (A ω,D ω)) (fun ω => (A' ω,D' ω)) P Q := by
  let F := fun y : E × C(ℝ≥0,ℝ) => (y.1,(fun t : ℝ≥0 => y.2 t))
  have hF : Measurable F := measurable_fst.prodMk
    (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd)
  have hm : MeasurableSpace.comap F (inferInstance : MeasurableSpace (E × (ℝ≥0 → ℝ))) =
      (inferInstance : MeasurableSpace (E × C(ℝ≥0,ℝ))) := by
    change MeasurableSpace.comap (Prod.map id (fun w : C(ℝ≥0,ℝ) => fun t : ℝ≥0 => w t))
      (inferInstance : MeasurableSpace (E × (ℝ≥0 → ℝ))) = _
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_id, continuousInput_raw_comap]
    rfl
  refine ⟨(hA.prodMk hD).aemeasurable,(hA'.prodMk hD').aemeasurable,?_⟩
  apply Measure.ext
  intro S hS
  have hSm : MeasurableSet[MeasurableSpace.comap F inferInstance] S := hm.symm ▸ hS
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hSm
  rw [Measure.map_apply (hA.prodMk hD) (hF hV),
    Measure.map_apply (hA'.prodMk hD') (hF hV)]
  exact ((Measure.map_apply_of_aemeasurable h.aemeasurable_fst hV).symm.trans
    (congrArg (fun μ : Measure (E × (ℝ≥0 → ℝ)) => μ V) h.map_eq)).trans
    (Measure.map_apply_of_aemeasurable h.aemeasurable_snd hV)

private abbrev PicardStepObservations := (Unit × ℝ≥0) ⊕ (ℝ≥0 ⊕ ℝ≥0)

private def fixedWallPicardInput (σ : ℝ → ℝ)
    (z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :
    (Unit → ℝ≥0 → ℝ) × (Unit → ℝ≥0 → ℝ) × ((ℝ≥0 ⊕ ℝ≥0) → ℝ) :=
  (fun _ t => z.1 t, fun _ t => σ (z.2 t), fun i => Sum.elim z.1 z.2 i)

private theorem measurable_fixedWallPicardInput (σ : ℝ → ℝ) (hσ : Continuous σ) :
    Measurable (fixedWallPicardInput σ) := by
  refine (Measurable.of_eval fun _ => measurable_fst).prodMk
    ((Measurable.of_eval fun _ => Measurable.of_eval fun t =>
      hσ.measurable.comp ((measurable_pi_apply t).comp measurable_snd)).prodMk ?_)
  apply Measurable.of_eval
  rintro (t | t)
  · exact (measurable_pi_apply t).comp measurable_fst
  · exact (measurable_pi_apply t).comp measurable_snd

private def fixedWallInputObservation (b : ℝ → ℝ)
    (z : PicardStepObservations → ℝ) : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) :=
  (fun t => z (.inr (.inl t)),
    fun t => z (.inr (.inr 0)) +
      adaptedTimePrimitive (fun s (f : PicardStepObservations → ℝ) => b (f (.inr (.inr s)))) t z +
      z (.inl ((),t)))

private theorem measurable_fixedWallInputObservation (b : ℝ → ℝ) (hb : Continuous b) :
    Measurable (fixedWallInputObservation b) := by
  refine (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk ?_
  apply Measurable.of_eval
  intro t
  apply Measurable.add _ (measurable_pi_apply _)
  apply (measurable_pi_apply _).add
  apply Measurable.limsup
  intro n
  apply Finset.measurable_fun_sum
  intro i hi
  exact (hb.measurable.comp (measurable_pi_apply _)).mul_const _

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}

/-- Joint path law of the input to a genuine reflected Picard successor.
The same fixed state at time zero may be random on each basis; its law
is already part of the retained path data. -/
theorem fixedWallPicard_step_identDistrib
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hC : IsBrownianReal C Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : StronglyAdapted 𝒢 C)
    (hinc : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q)
    [P.IsComplete] [Q.IsComplete]
    (σ b : ℝ → ℝ) (hσ : Continuous σ) (hb : Continuous b)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted 𝒢 Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (D : Ω → GlobalData) (E : Ω' → GlobalData)
    (l u : ℝ) (hlu : l < u)
    (hDwall : ∀ ω, (D ω).lower = ContinuousMap.const _ l ∧ (D ω).upper = ContinuousMap.const _ u)
    (hEwall : ∀ ω, (E ω).lower = ContinuousMap.const _ l ∧ (E ω).upper = ContinuousMap.const _ u)
    (hD : ∀ᵐ ω ∂P, ∀ t, (D ω).input t = X 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) +
      continuousLocalIto hB ℱ hBa hind (fun t ω => σ (X t ω))
        (fun t => hσ.comp_stronglyMeasurable (hXa t)) (hXc.mono fun _ hc => hσ.comp hc) t ω)
    (hE : ∀ᵐ ω ∂Q, ∀ t, (E ω).input t = Y 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) +
      continuousLocalIto hC 𝒢 hCa hinc (fun t ω => σ (Y t ω))
        (fun t => hσ.comp_stronglyMeasurable (hYa t)) (hYc.mono fun _ hc => hσ.comp hc) t ω)
    (hLaw : IdentDistrib (fun ω => ((fun t => B t ω),(fun t => X t ω)))
      (fun ω => ((fun t => C t ω),(fun t => Y t ω))) P Q) :
    IdentDistrib (fun ω => ((fun t => B t ω),(fun t => additiveReflectedPath D t ω)))
      (fun ω => ((fun t => C t ω),(fun t => additiveReflectedPath E t ω))) P Q := by
  let K := fun t ω => σ (X t ω)
  let L := fun t ω => σ (Y t ω)
  let RX := fun i ω => Sum.elim (fun t => B t ω) (fun t => X t ω) i
  let RY := fun i ω => Sum.elim (fun t => C t ω) (fun t => Y t ω) i
  let aX : StronglyAdapted ℱ K := fun t => hσ.comp_stronglyMeasurable (hXa t)
  let aY : StronglyAdapted 𝒢 L := fun t => hσ.comp_stronglyMeasurable (hYa t)
  let cX := hXc.mono fun _ hc => hσ.comp hc
  let cY := hYc.mono fun _ hc => hσ.comp hc
  have hi := continuousLocalIto_joint_path_identDistrib
    (fun _ : Unit => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun _ : Unit => hC) 𝒢 (fun _ => hCa) (fun _ => hinc)
    (fun _ => K) (fun _ => aX) (fun _ => cX)
    (fun _ => L) (fun _ => aY) (fun _ => cY) RX RY
    (hLaw.comp (measurable_fixedWallPicardInput σ hσ))
  have ho := hi.comp (measurable_fixedWallInputObservation b hb)
  let XD := fun ω => ((fun t => B t ω),(fun t => (D ω).input t))
  let YE := fun ω => ((fun t => C t ω),(fun t => (E ω).input t))
  have hoX : (fun ω => fixedWallInputObservation b
      (fun z => itoObservation (fun _ : Unit => hB) ℱ (fun _ => hBa) (fun _ => hind)
        (fun _ => K) (fun _ => aX) (fun _ => cX) RX z ω)) =ᵐ[P] XD := by
    filter_upwards [hD,hXc] with ω hd hc
    refine Prod.ext ?_ ?_
    · rfl
    funext t
    change X 0 ω +
      adaptedTimePrimitive (fun s ω => b (X s ω)) t ω +
      continuousLocalIto hB ℱ hBa hind K aX cX t ω = (D ω).input t
    rw [adaptedTimePrimitive_eq_integral (fun s ω => b (X s ω)) ω (hb.comp hc),hd t]
  have hoY : (fun ω => fixedWallInputObservation b
      (fun z => itoObservation (fun _ : Unit => hC) 𝒢 (fun _ => hCa) (fun _ => hinc)
        (fun _ => L) (fun _ => aY) (fun _ => cY) RY z ω)) =ᵐ[Q] YE := by
    filter_upwards [hE,hYc] with ω he hc
    refine Prod.ext ?_ ?_
    · rfl
    funext t
    change Y 0 ω +
      adaptedTimePrimitive (fun s ω => b (Y s ω)) t ω +
      continuousLocalIto hC 𝒢 hCa hinc L aY cY t ω = (E ω).input t
    rw [adaptedTimePrimitive_eq_integral (fun s ω => b (Y s ω)) ω (hb.comp hc),he t]
  have hRaw := (IdentDistrib.of_ae_eq ho.aemeasurable_fst hoX).symm.trans
    (ho.trans (IdentDistrib.of_ae_eq ho.aemeasurable_snd hoY))
  have hXD : Measurable XD := hRaw.aemeasurable_fst.nullMeasurable.measurable_of_complete
  have hYE : Measurable YE := hRaw.aemeasurable_snd.nullMeasurable.measurable_of_complete
  have hDX : Measurable (fun ω => (D ω).input) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply t).comp (measurable_snd.comp hXD)
  have hEY : Measurable (fun ω => (E ω).input) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply t).comp (measurable_snd.comp hYE)
  have hCont := identDistrib_continuousInput_of_raw (measurable_fst.comp hXD)
    (measurable_fst.comp hYE) hDX hEY hRaw
  let f := fun z : (ℝ≥0 → ℝ) × C(ℝ≥0,ℝ) => (z.1,
    (fun t => globalMap (fixedWallReflectionData l u hlu z.2) t))
  have hf : Measurable f := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (ContinuousMap.measurable_eval t).comp
      (measurable_globalMap.comp ((measurable_fixedWallReflectionData l u hlu).comp measurable_snd)))
  have heD : (fun ω => f ((fun t => B t ω),(D ω).input)) =
      fun ω => ((fun t => B t ω),(fun t => additiveReflectedPath D t ω)) := by
    funext ω
    simp only [f, additiveReflectedPath,
      fixedWallReflectionData_eq_of_walls _ l u hlu (hDwall ω).1 (hDwall ω).2]
  have heE : (fun ω => f ((fun t => C t ω),(E ω).input)) =
      fun ω => ((fun t => C t ω),(fun t => additiveReflectedPath E t ω)) := by
    funext ω
    simp only [f, additiveReflectedPath,
      fixedWallReflectionData_eq_of_walls _ l u hlu (hEwall ω).1 (hEwall ω).2]
  have h := hCont.comp hf
  change IdentDistrib (fun ω => f ((fun t => B t ω),(D ω).input))
    (fun ω => f ((fun t => C t ω),(E ω).input)) P Q at h
  rwa [heD,heE] at h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
