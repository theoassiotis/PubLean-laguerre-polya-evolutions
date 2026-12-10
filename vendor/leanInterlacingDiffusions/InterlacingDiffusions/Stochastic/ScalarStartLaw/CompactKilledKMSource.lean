module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStoppedParameterLaw
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularStoppedWeakLaw

/-! The compact Karlin–McGregor identity for actual independent source
diffusions with coefficients satisfying (R). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem observationLaw_eq_of_scale_transport
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ v, Measurable (X v))
    (hc : ∀ ω, Continuous (fun v => X v ω))
    (Y : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hY : Y = fun v ω => g (X v ω)) (l u L U : ℝ) (V t : ℝ≥0)
    (hExit : ∀ ω, scalarInteriorExit X L U V ω = scalarInteriorExit Y l u V ω) :
    compactObservationLaw (Measure.map (fun ω =>
      (⟨fun v => X v ω,hc ω⟩ : ContinuousMap ℝ≥0 ℝ)) P) L U V g t =
      Measure.map (Y t) (P.restrict {ω | t < scalarInteriorExit Y l u V ω}) := by
  let W := fun ω => (⟨fun v => X v ω,hc ω⟩ : ContinuousMap ℝ≥0 ℝ)
  have hw : Measurable W := ContinuousMap.measurable_iff_eval.mpr hX
  let D := {w | t < compactContinuousPathExit L U V w}
  have hD : MeasurableSet D :=
    measurableSet_lt (α := ℝ≥0) measurable_const (measurable_compactContinuousPathExit L U V)
  have hObs : Measurable (fun w : ContinuousMap ℝ≥0 ℝ => g (w t)) :=
    hg.comp (ContinuousMap.measurable_eval t)
  change Measure.map (fun w => g (w t)) ((Measure.map W P).restrict D) = _
  rw [Measure.restrict_map hw hD, Measure.map_map hObs hw,
    show (fun w : ContinuousMap ℝ≥0 ℝ => g (w t)) ∘ W = Y t by rw [hY]; rfl]
  congr 2
  ext ω
  change t < compactContinuousPathExit L U V (W ω) ↔ t < scalarInteriorExit Y l u V ω
  rw [show compactContinuousPathExit L U V (W ω) = scalarInteriorExit X L U V ω from
    compactContinuousPathExit_eq X hc L U V ω, hExit ω]

private theorem compactCollisionKilledLaw_eq_of_scale_transport
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (g : ℝ → ℝ)
    (l u L U : ℝ) (V t : ℝ≥0) (hMono : StrictMonoOn g (Ioo L U))
    (hY : ∀ v ω i, Y v ω i = g (X v ω i))
    (hExit : ∀ ω i, scalarInteriorExit (fun v ω => X v ω i) L U V ω =
      scalarInteriorExit (fun v ω => Y v ω i) l u V ω) :
    compactCollisionKilledLaw P X L U V t g = compactCollisionKilledLaw P Y l u V t id := by
  have hAlive (ω : Ω) : ω ∈ compactVectorSurvival X L U V (fun _ => t) ↔
      ω ∈ compactVectorSurvival Y l u V (fun _ => t) := by
    change (∀ i, t < scalarInteriorExit (fun v ω => X v ω i) L U V ω) ↔
      (∀ i, t < scalarInteriorExit (fun v ω => Y v ω i) l u V ω)
    simp only [hExit]
  have hEq : (collisionEvent X t)ᶜ ∩ compactVectorSurvival X L U V (fun _ => t) =
      (collisionEvent Y t)ᶜ ∩ compactVectorSurvival Y l u V (fun _ => t) := by
    ext ω
    simp only [mem_inter_iff, hAlive ω, and_congr_left_iff]
    intro hω
    have hx (v : ℝ≥0) (hv : v ≤ t) (i : Fin n) : X v ω i ∈ Ioo L U := by
      have h := boundedClosedExitTime_before
        (scalarInteriorSensor (fun s ω => X s ω i) L U) V ω v (hv.trans_lt ((hAlive ω).mpr hω i))
      change 0 < min (X v ω i-L) (U-X v ω i) at h
      exact ⟨sub_pos.mp (lt_min_iff.mp h).1, sub_pos.mp (lt_min_iff.mp h).2⟩
    apply not_congr
    constructor
    · rintro ⟨v,hv,hc⟩
      refine ⟨v,hv,?_⟩
      intro he
      apply hc
      intro i j hij
      apply he
      rw [hY, hY, hij]
    · rintro ⟨v,hv,hc⟩
      refine ⟨v,hv,?_⟩
      intro he
      apply hc
      intro i j hij
      apply he
      rw [hY, hY] at hij
      exact hMono.injOn (hx v hv i) (hx v hv j) hij
  have hObs : (fun ω i => g (X t ω i)) = fun ω i => id (Y t ω i) := by
    funext ω i
    exact (hY t ω i).symm
  rw [compactCollisionKilledLaw, compactCollisionKilledLaw, hEq, hObs]

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {n : ℕ} {D : Fin n → ℝ≥0 → Ω' → ℝ}
  {hD : ∀ i, IsBrownianReal (D i) Q} {𝒢 : Filtration ℝ≥0 mΩ'}
  {hDa : ∀ i, StronglyAdapted 𝒢 (D i)}
  {hindD : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (𝒢 s) Q}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} {V : ℝ≥0}

/-- Reuse the checked scalar killed kernel on its own basis. On the supplied
independent vector Brownian basis, actual source coordinates killed at their
first collision or compact exit have the determinant law built from the
same individual scalar rows. -/
theorem exists_compact_source_karlinMcGregor
    (F : CompactScalarKernelFamily a b l u V hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (A U c : ℝ) (hc : c ∈ I)
    (hAl : A < l) (hlu : l < u) (huU : u < U) (hI : Icc A U ⊆ I)
    (hNullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hNullQ : ∀ N : Set Ω', Q N=0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => D i t ω-D i s ω) inferInstance) (𝒢 s) Q)
    (x : Fin n → ℝ) (hx : StrictMono x) (hX : ∀ i, x i ∈ Ioo l u)
    (T : ℝ≥0) (hT : 0 < T) (hTV : T < V) :
    ∃ (S : ∀ i, ScalarStoppedPrefixSDE Q (D i) (hD i) 𝒢 (hDa i) (hindD i)
        (fun z => Real.sqrt (2*a z)) b l u (x i) V)
      (p : ℝ → ℝ → ℝ),
      (∀ i, ∃ C : ℝ≥0, ∀ᵐ ω ∂Q, ∀ r, ‖(S i).noise r ω‖ ≤ (C : ℝ)) ∧
      iIndepFun (fun i ω r => (S i).path r ω) Q ∧
      (∀ i, Measurable (p (x i)) ∧ (∀ z, 0 ≤ p (x i) z) ∧ Integrable (p (x i)) volume ∧
        (S i).killedLaw T = volume.withDensity (fun z => ENNReal.ofReal (p (x i) z))) ∧
      (∀ f : (Fin n → ℝ) → ℝ, Measurable f →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) →
          (∫ y, f y ∂compactCollisionKilledLaw Q (fun r ω i => (S i).path r ω) l u V T id) =
            ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i => (S i).killedLaw T)) ∧
      (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)]
        determinantKernel p x) ∧
      compactCollisionKilledLaw Q (fun r ω i => (S i).path r ω) l u V T id =
        ((Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)).withDensity
          (fun z => ENNReal.ofReal (determinantKernel p x z)) := by
  have hAU := hAl.trans (hlu.trans huU)
  have hV : 0 < V := hT.trans hTV
  have hsmall := (Icc_subset_Icc hAl.le huU.le).trans hI
  have hA : A ∈ I := hI (left_mem_Icc.mpr hAU.le)
  have hU : U ∈ I := hI (right_mem_Icc.mpr hAU.le)
  have hl : l ∈ I := hsmall (left_mem_Icc.mpr hlu.le)
  have hu : u ∈ I := hsmall (right_mem_Icc.mpr hlu.le)
  have hxI (i) : x i ∈ I := hsmall ⟨(hX i).1.le,(hX i).2.le⟩
  obtain ⟨M⟩ := exists_regular_scale_model R A U c hAU hI hc
  let s := scalarScalePrimitive a b c 1
  let ξ := s ∘ x
  let Z (i : Fin n) (z : ℝ) := (exists_global_scalar_bounded (hD i) 𝒢 (hDa i) (hindD i)
    (fun _ _ hN => hNullQ _ hN) M.noise M.L M.D M.lip M.bound z).some
  let Z₀ (z : ℝ) := (exists_global_scalar_bounded hB ℱ hBa hind hNullP
    M.noise M.L M.D M.lip M.bound z).some
  have hModel (i : Fin n) := M.toStoppedAtAnchor R A l (x i) u U c hc
    hAl (hX i).1 (hX i).2 huU hI V hV (Z i (ξ i))
  choose S hPath hClock C hC using hModel
  let X := fun r ω i => (Z i (ξ i)).path r ω
  let Y := fun r ω i => (S i).path r ω
  have hXa : StronglyAdapted 𝒢 X := by
    intro r
    let : MeasurableSpace Ω' := 𝒢 r
    exact (Measurable.of_eval fun i => ((Z i (ξ i)).adapted r).measurable).stronglyMeasurable
  have hXc (ω) : Continuous (fun r => X r ω) := continuous_pi (fun i => (Z i (ξ i)).continuous_path ω)
  have hX0 (ω) : X 0 ω = ξ := funext (fun i => (Z i (ξ i)).initial ω)
  have hScale := R.scalePrimitive_strictMonoOn hc (by norm_num : (0:ℝ)<1)
  have hξm : StrictMono ξ := fun i j hij => hScale (hxI i) (hxI j) (hx hij)
  have hImage : Icc (s A) (s U) ⊆ s '' I := by
    rw [← R.scalePrimitive_image_segment hc (by norm_num : (0:ℝ)<1) hAU.le hI]
    exact image_mono hI
  have hg (z) (hz : z ∈ Icc (s A) (s U)) : M.inverse z = scalarScaleInverse a b I c 1 z :=
    (M.inverse_eq z hz).self_of_nhds
  have hDom : Ioo (s l) (s u) ⊆ Icc (s A) (s U) := fun z hz =>
    ⟨(hScale hA hl hAl).le.trans hz.1.le, hz.2.le.trans (hScale hu hU huU).le⟩
  have hgMono : StrictMonoOn M.inverse (Ioo (s l) (s u)) := by
    intro q hq r hr hqr
    rw [hg q (hDom hq), hg r (hDom hr)]
    by_contra! hn
    have h := hScale.monotoneOn (ScalarDiffusionRegularOn.scaleInverse_mem (hImage (hDom hr)))
      (ScalarDiffusionRegularOn.scaleInverse_mem (hImage (hDom hq))) hn
    rw [ScalarDiffusionRegularOn.scale_scaleInverse (hImage (hDom hr)),
      ScalarDiffusionRegularOn.scale_scaleInverse (hImage (hDom hq))] at h
    exact hqr.not_ge h
  have hgξ : M.inverse ∘ ξ = x := by
    funext i
    change M.inverse (s (x i)) = x i
    have hi : s (x i) ∈ Icc (s A) (s U) := hDom
      ⟨hScale hl (hxI i) (hX i).1, hScale (hxI i) hu (hX i).2⟩
    rw [hg _ hi]
    exact R.scaleInverse_scale hc (by norm_num) (hxI i)
  obtain ⟨d,hdm,hd0,hd⟩ := F.exists_positive_time_density R hsmall hV
  let p (z y : ℝ) := if h : z ∈ Ioo l u then d (⟨z,h⟩,⟨T,hT⟩) y else 0
  have hp (i) : Measurable (p (x i)) := by
    have hm := hdm.comp (measurable_const.prodMk measurable_id :
      Measurable (fun y : ℝ => ((⟨x i,hX i⟩,⟨T,hT⟩),y)))
    change Measurable (fun y => d (⟨x i,hX i⟩,⟨T,hT⟩) y) at hm
    simpa only [p,dite_eq_left (hX i)] using hm
  have hp0 (i y) : 0 ≤ p (x i) y := by simpa only [p,dite_eq_left (hX i)] using hd0 (⟨x i,hX i⟩,⟨T,hT⟩) y
  have hpi (i) : Integrable (p (x i)) volume := by
    simpa only [p,dite_eq_left (hX i)] using (hd (⟨x i,hX i⟩,⟨T,hT⟩)).1
  have hRows (i) : (S i).killedLaw T = volume.withDensity (fun y => ENNReal.ofReal (p (x i) y)) := by
    have he := regular_bounded_stopped_killedLaw_eq (hD i) hB 𝒢 ℱ (hDa i) hBa (hindD i) hind
      (fun _ _ hN => hNullQ _ hN) hNullP R A l (x i) u U hAl (hX i).1 (hX i).2 huU hI V hV
      (S i) (F.stopped ⟨x i,hX i⟩) (C i) (F.cap ⟨x i,hX i⟩) (hC i) (F.bounded _) T
    rw [he, ← F.kernel_apply]
    simpa only [p,dite_eq_left (hX i)] using (hd (⟨x i,hX i⟩,⟨T,hT⟩)).2
  let μ (z : ℝ) := Measure.map (Z₀ z).continuousPath P
  letI (z : ℝ) : IsFiniteMeasure (μ z) :=
    inferInstanceAs (IsFiniteMeasure (Measure.map (Z₀ z).continuousPath P))
  let K := globalScalarJointContinuousPathKernel M.lip Z
  letI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (globalScalarJointContinuousPathKernel M.lip Z))
  have hOne (i : Fin n) (z : ℝ) : Measure.map (Z i z).continuousPath Q = μ z :=
    (global_scalar_continuousPath_identDistrib (hσ := M.lip) M.bound (Z i z) (Z₀ z)).map_eq
  have hK (z) : K z = Measure.pi (fun i => μ (z i)) := by
    rw [globalScalarJointContinuousPathKernel_apply, globalScalarJointContinuousPath_product_law M.lip M.bound Z hPaths]
    simp only [hOne]
  have hK0 : Measure.map (continuousVectorFuture X hXc (fun _ => 0)) Q = K ξ := by
    rw [globalScalarJointContinuousPathKernel_apply]
    congr 1
    funext ω i
    ext r
    simp only [continuousVectorFuture, globalScalarJointContinuousPath,
      GlobalScalarSolution.continuousPath, ContinuousMap.coe_mk, zero_add, X]
  have hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime 𝒢 X hXa hXc T
      ∀ {E : Set Ω'}, MeasurableSet[hr.measurableSpace] E →
        Measure.map (continuousVectorFuture X hXc r) (Q.restrict E) =
          (Measure.map (fun ω => X (r ω) ω) (Q.restrict E)).bind K := by
    dsimp only
    intro E hE
    exact globalScalarJointContinuousPath_stoppedFuture_law_eq_bind M.lip M.bound Z hPaths hVector hNullQ
      ξ (cappedCollisionTime_isStoppingTime 𝒢 X hXa hXc T) T
      (ae_of_all _ (cappedCollisionTime_le X T)) hE
  have hObs (i) : compactObservationLaw (μ (ξ i)) (s l) (s u) V M.inverse T =
      (S i).killedLaw T := by
    rw [← hOne i]
    exact observationLaw_eq_of_scale_transport (Z i (ξ i)).path
      (fun v => (((Z i (ξ i)).adapted v).mono (𝒢.le v)).measurable)
      (Z i (ξ i)).continuous_path (S i).path M.inverse M.smooth.continuous.measurable
      (hPath i) l u (s l) (s u) V T (hClock i)
  have hDens (i) : compactObservationLaw (μ (ξ i)) (s l) (s u) V M.inverse T =
      volume.withDensity (fun z => ENNReal.ofReal (p (M.inverse (ξ i)) z)) := by
    rw [hObs i, hRows i, show M.inverse (ξ i) = x i from congrFun hgξ i]
  have hindX : iIndepFun (fun i ω r => (S i).path r ω) Q := by
    choose H hHm hHe using fun i => exists_measurable_global_scalar_path_map M.lip M.bound (Z i (ξ i))
    let J (i : Fin n) (w : ℝ≥0 → ℝ) (r : ℝ≥0) := M.inverse (H i w r)
    have hJ (i) : Measurable (J i) := Measurable.of_eval (fun r =>
      M.smooth.continuous.measurable.comp ((measurable_pi_apply r).comp (hHm i)))
    refine (hPaths.comp J hJ).congr (fun i => (hHe i).mono fun ω hω => ?_)
    funext r
    rw [hPath i]
    change M.inverse (H i (fun v => D i v ω) r) =
      M.inverse ((Z i (ξ i)).path r ω)
    rw [hω r]
  have he := compactCollisionKilledLaw_eq_determinant X hXa hXc ξ hξm hX0 (s l) (s u) V T hTV
    μ K hK hK0 hLaw M.inverse M.smooth.continuous.measurable hgMono volume p
    (fun i => by simpa only [show M.inverse (ξ i) = x i from congrFun hgξ i] using hp i)
    (fun i => by simpa only [show M.inverse (ξ i) = x i from congrFun hgξ i] using hp0 i)
    (fun i => by simpa only [show M.inverse (ξ i) = x i from congrFun hgξ i] using hpi i) hDens
  have hTransport := compactCollisionKilledLaw_eq_of_scale_transport Q X Y M.inverse
    l u (s l) (s u) V T hgMono (fun r ω i => congrFun (congrFun (hPath i) r) ω)
    (fun ω i => hClock i ω)
  rw [hgξ, hTransport] at he
  refine ⟨S,p,fun i => ⟨C i,hC i⟩,hindX,fun i => ⟨hp i,hp0 i,hpi i,hRows i⟩,?_,he⟩
  intro f hf hBound
  obtain ⟨B,hB0,hBf⟩ := hBound
  have h := integral_compactCollisionKilledLaw_eq X hXa hXc ξ hξm hX0 (s l) (s u) V T hTV
      μ K hK hK0 hLaw M.inverse M.smooth.continuous.measurable hgMono f hf B hB0 hBf
  rw [hTransport] at h
  simp only [hObs] at h
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
