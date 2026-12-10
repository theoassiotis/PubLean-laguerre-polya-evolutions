module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMCollision
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMeasure

/-! The actual compact collision-killed law, obtained by keeping the strict
survival event throughout the alternating test calculation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}

/-- The literal terminal law on the event of no collision and survival of
all coordinates. The increasing map returns the physical coordinates. -/
def compactCollisionKilledLaw (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (l u : ℝ) (V T : ℝ≥0) (g : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.map (fun ω i => g (X T ω i))
    (P.restrict ((collisionEvent X T)ᶜ ∩ compactVectorSurvival X l u V (fun _ => T)))

instance isFiniteMeasure_compactCollisionKilledLaw (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → Fin n → ℝ) (l u : ℝ) (V T : ℝ≥0) (g : ℝ → ℝ) :
    IsFiniteMeasure (compactCollisionKilledLaw P X l u V T g) := by
  unfold compactCollisionKilledLaw
  infer_instance

/-- The actual ordered killed law is the alternating action of the
coordinatewise killed marginals. This is a signed equality for every
bounded measurable terminal test. -/
theorem integral_compactCollisionKilledLaw_eq
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω)) (ξ : Fin n → ℝ) (hξ : StrictMono ξ)
    (h0 : ∀ ω, X 0 ω = ξ) (l u : ℝ) (V T : ℝ≥0) (hTV : T < V)
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)) [IsMarkovKernel K]
    (hK : ∀ z, K z = Measure.pi (fun i => μ (z i)))
    (hK0 : Measure.map (continuousVectorFuture X hX (fun _ => 0)) P = K ξ)
    (hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
      ∀ {D : Set Ω}, MeasurableSet[hr.measurableSpace] D →
        Measure.map (continuousVectorFuture X hX r) (P.restrict D) =
          (Measure.map (fun ω => X (r ω) ω) (P.restrict D)).bind K)
    (g : ℝ → ℝ) (hg : Measurable g) (hgm : StrictMonoOn g (Ioo l u))
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂compactCollisionKilledLaw P X l u V T g) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi
        (fun i => compactObservationLaw (μ (ξ i)) l u V g T) := by
  let S := compactVectorSurvival X l u V (fun _ => T)
  let D := collisionEvent X T
  let W := continuousVectorFuture X hX (fun _ => 0)
  let Y := fun ω i => g (X T ω i)
  let F := chamberAlternatingExtension f
  let G := compactJointSurvivalTest l u V g F
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hW := measurable_continuousVectorFuture X hX hXm (fun _ => 0) measurable_const
  have hY : Measurable Y := Measurable.of_eval (fun i => hg.comp ((measurable_pi_apply i).comp (hXm T)))
  have hF := measurable_chamberAlternatingExtension hf
  have hs : MeasurableSet S := by
    have hr : IsStoppingTime ℱ (fun _ : Ω => (T : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
    exact hr.measurableSpace_le _ (measurableSet_compactVectorSurvival_stopped X hXa hX l u V hr)
  have hd : MeasurableSet D := ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hX T)
  have heq (ω : Ω) : G (T,W ω) = S.indicator (F ∘ Y) ω := by
    have he : (T,W ω) ∈ compactJointSurvival l u V ↔ ω ∈ S := by
      change (∀ i, T < compactContinuousPathExit l u V (W ω i)) ↔
        ∀ i, T < scalarInteriorExit (fun t ω => X t ω i) l u V ω
      simp only [W, continuousVectorFuture, zero_add]
      exact forall_congr' fun i => by
        rw [compactContinuousPathExit_eq (fun t ω => X t ω i)
          (fun ω => (continuous_apply i).comp (hX ω)) l u V ω]
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      unfold G compactJointSurvivalTest
      rw [indicator_of_mem (he.mpr hω)]
      simp only [W, continuousVectorFuture, ContinuousMap.coe_mk, zero_add, Function.comp_apply, Y]
    · rw [indicator_of_notMem hω]
      exact indicator_of_notMem (fun h => hω (he.mp h)) _
  have hAll : (∫ ω in S, F (Y ω) ∂P) =
      ∫ y, F y ∂Measure.pi (fun i => compactObservationLaw (μ (ξ i)) l u V g T) := by
    change (∫ ω in S, (F ∘ Y) ω ∂P) = _
    rw [← integral_indicator hs]
    simp_rw [← heq]
    have hGT : Measurable (fun w => G (T,w)) :=
      (measurable_compactJointSurvivalTest l u V g hg F hF).comp measurable_prodMk_left
    rw [← integral_map hW.aemeasurable hGT.aestronglyMeasurable, hK0, hK]
    exact integral_compactJointSurvivalTest_eq_pi _ l u V g hg T F hF
  have hZero : (∫ ω in D ∩ S, F (Y ω) ∂P) = 0 :=
    integral_compact_collision_alternating_eq_zero X hXa hX l u V T hTV μ K hK hLaw
      g hg f hf C hC hB
  have hInt : Integrable (F ∘ Y) (P.restrict S) :=
    (integrable_const ((n.factorial : ℝ)*C)).mono' (hF.comp hY).aestronglyMeasurable
      (ae_of_all _ (fun ω => norm_chamberAlternatingExtension_le f C hC hB (Y ω)))
  have hSplit := integral_add_compl hd hInt
  rw [Measure.restrict_restrict hd, Measure.restrict_restrict hd.compl] at hSplit
  change (∫ ω in D ∩ S, F (Y ω) ∂P) +
    (∫ ω in Dᶜ ∩ S, F (Y ω) ∂P) = (∫ ω in S, F (Y ω) ∂P) at hSplit
  rw [hZero, zero_add] at hSplit
  change (∫ y, f y ∂Measure.map Y (P.restrict (Dᶜ ∩ S))) = _
  rw [integral_map hY.aemeasurable hf.aestronglyMeasurable, ← hAll, ← hSplit]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hd.compl.inter hs)] with ω hω
  have hOrder : StrictMono (X T ω) :=
    strictMono_of_no_collision (fun t => X t ω) (hX ω) ((h0 ω).symm ▸ hξ) T
      (fun t ht => by by_contra hn; exact hω.1 ⟨t, ht, hn⟩)
  have hInside (i : Fin n) : X T ω i ∈ Ioo l u := by
    have hi := boundedClosedExitTime_before
      (scalarInteriorSensor (fun t ω => X t ω i) l u) V ω T (hω.2 i)
    change 0 < min (X T ω i-l) (u-X T ω i) at hi
    exact ⟨sub_pos.mp (lt_min_iff.mp hi).1, sub_pos.mp (lt_min_iff.mp hi).2⟩
  have hYmono : StrictMono (Y ω) := fun i j hij => hgm (hInside i) (hInside j) (hOrder hij)
  exact (chamberAlternatingExtension_eq f hYmono).symm

/-- An actual compact collision-killed law with L¹ scalar rows has the
Karlin–McGregor signed determinant density, which is nonnegative almost
everywhere on the strict terminal chamber. -/
theorem compactCollisionKilledLaw_eq_determinant
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω)) (ξ : Fin n → ℝ) (hξ : StrictMono ξ)
    (h0 : ∀ ω, X 0 ω = ξ) (l u : ℝ) (V T : ℝ≥0) (hTV : T < V)
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)) [IsMarkovKernel K]
    (hK : ∀ z, K z = Measure.pi (fun i => μ (z i)))
    (hK0 : Measure.map (continuousVectorFuture X hX (fun _ => 0)) P = K ξ)
    (hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
      ∀ {D : Set Ω}, MeasurableSet[hr.measurableSpace] D →
        Measure.map (continuousVectorFuture X hX r) (P.restrict D) =
          (Measure.map (fun ω => X (r ω) ω) (P.restrict D)).bind K)
    (g : ℝ → ℝ) (hg : Measurable g) (hgm : StrictMonoOn g (Ioo l u))
    (m : Measure ℝ) [SigmaFinite m] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (g (ξ i)))) (hpos : ∀ i y, 0 ≤ p (g (ξ i)) y)
    (hpi : ∀ i, Integrable (p (g (ξ i))) m)
    (hd : ∀ i, compactObservationLaw (μ (ξ i)) l u V g T =
      m.withDensity (fun y => ENNReal.ofReal (p (g (ξ i)) y))) :
    (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)]
      determinantKernel p (g ∘ ξ)) ∧
    compactCollisionKilledLaw P X l u V T g =
      ((Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p (g ∘ ξ) y)) := by
  let ν := compactCollisionKilledLaw P X l u V T g
  let M := (Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)
  let k := determinantKernel p (g ∘ ξ)
  have hk : Integrable k M := (integrable_determinantKernel_of_scalar m p (g ∘ ξ) hpi).integrableOn
  have hTest (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
      (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
      (∫ y, f y ∂ν) = ∫ y, k y * f y ∂M := by
    obtain ⟨C,hC,hB⟩ := hb
    rw [integral_compactCollisionKilledLaw_eq X hXa hX ξ hξ h0 l u V T hTV μ K hK hK0 hLaw
      g hg hgm f hf C hC hB]
    exact integral_alternating_of_killed_scalar_rows m p (g ∘ ξ) _ hp hpos hpi hd f hf C hC hB
  exact ⟨ae_nonneg_of_bounded_test_integrals ν M k hk hTest,
    measure_eq_withDensity_of_bounded_test_integrals ν M k hk hTest⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
