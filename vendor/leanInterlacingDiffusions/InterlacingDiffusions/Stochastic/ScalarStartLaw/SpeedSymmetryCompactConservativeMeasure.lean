module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryTimeIntegral
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactCrossDuality

/-! The full conservative resolvent is a finite law on the closed compact
carrier. Its bounded Borel tests and setwise Laplace representation refer
to the same actual path. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- A full discounted scalar path law with its checked actual path
integrals. The support condition permits tests bounded only on the carrier. -/
structure FullScalarDiscountedLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (J : Set ℝ) (rate : ℝ) where
  law : Measure ℝ
  finite : IsFiniteMeasure law
  support : law Jᶜ = 0
  mass : law univ = scalarResolventTimeMeasure rate univ
  test : ∀ f : ℝ → ℝ, Measurable f → (∃ D : ℝ, ∀ z ∈ J, ‖f z‖ ≤ D) →
    (∫ z, f z ∂law) = ∫ ω, scalarDiscountOccupation (fun t => X t ω) ⊤ rate f ∂P
  laplace : ∀ S : Set ℝ, MeasurableSet S →
    law.real S = ∫ t in Ioi (0 : ℝ), Real.exp (-rate * t) * (Measure.map (X t.toNNReal) P).real S

/-- Construct the actual conservative resolvent, preserving the extended
state path even at its absorbing points. -/
theorem exists_fullScalarDiscountedLaw_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {J : Set ℝ} (hJ : MeasurableSet J) (hXJ : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ J)
    {rate : ℝ} (hRate : 0 < rate) : Nonempty (FullScalarDiscountedLaw P X J rate) := by
  obtain ⟨Y, _, hYm, hYX⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification X hXm hXc
  let W (t : ℝ) (ω : Ω) := Y t.toNNReal ω
  let U := uncurry W
  let ρ := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite hRate
  let ν := scalarPathResolvent P W rate
  have hU : Measurable U := hYm.measurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hUj : ∀ᵐ q ∂ρ.prod P, U q ∈ J := by
    apply (Measure.ae_prod_iff_ae_ae (hU hJ)).mpr
    exact Eventually.of_forall fun t => by
      filter_upwards [hYX, hXJ] with ω h₁ h₂
      change Y t.toNNReal ω ∈ J
      rw [h₁]
      exact h₂ _
  refine ⟨⟨ν, scalarPathResolvent_isFinite P W hRate, ?_, ?_, ?_, ?_⟩⟩
  · change Measure.map U (ρ.prod P) Jᶜ = 0
    rw [Measure.map_apply hU hJ.compl]
    apply ae_eq_empty.mp
    filter_upwards [hUj] with q hq
    exact eq_false (fun hn => hn hq)
  · change Measure.map U (ρ.prod P) univ = ρ univ
    rw [Measure.map_apply hU MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
      Measure.prod_prod]
    have hP : P univ = 1 := measure_univ
    rw [hP, mul_one]
  · rintro f hf ⟨D, hD⟩
    have hi : Integrable (fun q => f (U q)) (ρ.prod P) :=
      (MemLp.of_bound (hf.comp hU).aestronglyMeasurable D
        (hUj.mono fun q hq => hD _ hq) : MemLp (fun q => f (U q)) 1 (ρ.prod P)).integrable le_rfl
    change (∫ z, f z ∂Measure.map U (ρ.prod P)) = _
    rw [integral_map hU.aemeasurable hf.aestronglyMeasurable, integral_prod_symm _ hi]
    apply integral_congr_ae
    filter_upwards [hYX] with ω hω
    rw [show ρ = scalarResolventTimeMeasure rate from rfl, integral_scalarResolventTimeMeasure,
      scalarDiscountOccupation]
    simp only [le_top, ite_true]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change Real.exp (-rate * t) * f (Y t.toNNReal ω) =
        Real.exp (-rate * t) * f (X t.toNNReal ω)
      rw [hω]
  · intro S hS
    rw [show ν = scalarPathResolvent P W rate from rfl,
      measureReal_scalarPathResolvent_apply W hU hS hRate]
    have he (t : ℝ) : Measure.map (W t) P = Measure.map (X t.toNNReal) P :=
      Measure.map_congr (hYX.mono fun _ hω => hω t.toNNReal)
    simp only [he]

/-- Locally continuous tests on the closed carrier can be evaluated directly
under the actual conservative law. -/
theorem FullScalarDiscountedLaw.test_continuousOn_compact
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {l u rate : ℝ} (L : FullScalarDiscountedLaw P X (Icc l u) rate)
    (hlu : l ≤ u) (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc l u)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l u)) :
    (∫ z, f z ∂L.law) = ∫ ω, scalarDiscountOccupation (fun t => X t ω) ⊤ rate f ∂P := by
  let clip (z : ℝ) := max l (min u z)
  have hClip (z : ℝ) : clip z ∈ Icc l u :=
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have he (z : ℝ) (hz : z ∈ Icc l u) : clip z = z := by
    simp only [clip, min_eq_right hz.2, max_eq_right hz.1]
  let g (z : ℝ) := f (clip z)
  have hg : Continuous g := hf.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hClip
  have hEq (z : ℝ) (hz : z ∈ Icc l u) : g z = f z := congrArg f (he z hz)
  calc
    _ = ∫ z, g z ∂L.law := by
      apply integral_congr_ae
      have h : ∀ᵐ z ∂L.law, z ∈ Icc l u := ae_iff.mpr L.support
      exact h.mono fun z hz => (hEq z hz).symm
    _ = ∫ ω, scalarDiscountOccupation (fun t => X t ω) ⊤ rate g ∂P := L.test g hg.measurable
      ((isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hg.continuousOn)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hX] with ω hw
      simp only [scalarDiscountOccupation, le_top, ite_true]
      apply integral_congr_ae
      exact Eventually.of_forall fun t =>
        congrArg (fun v => Real.exp (-rate * t) * v) (hEq _ (hw _))

namespace ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The full compact absorbed discounted marginal, including the endpoint
mass of the actual stopped path. -/
def absorbedResolventLaw {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I) {rate : ℝ} (hRate : 0 < rate) :
    FullScalarDiscountedLaw P F.path (Icc l u) rate :=
  (exists_fullScalarDiscountedLaw_of_continuous F.path
    (fun t => (F.path_adapted t).mono (ℱ.le t)) (F.path_continuous R hlx hxu hI)
    measurableSet_Icc (F.path_mem_compact R hlx hxu hI) hRate).some

end ScalarCompactHorizonFamily

namespace ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

/-- The genuine reflected compact resolvent measure at a supplied start. -/
def reflectedResolventLaw (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) :
    FullScalarDiscountedLaw P F.path (Icc l u) rate :=
  let h := F.path_regular R hc hAl hlu huC hseg
  (exists_fullScalarDiscountedLaw_of_continuous F.path
    (fun t => (F.path_adapted t).mono (ℱ.le t)) (h.mono fun _ hw => hw.1)
    measurableSet_Icc (h.mono fun _ hw => hw.2) hRate).some

end ScalarCompactReflectedScaleFamily
end InterlacingDiffusions.Stochastic
