import GLNSpde.Entire.PositiveGLGibbsAvoidance
import GLNSpde.Entire.PositiveGLGibbsExteriorCoordinates
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.WithDensity

/-! The exterior-measurable bridge kernel in Proposition 2.16. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GLNSpde
open Draft

private theorem isOpen_gibbsPositivePath {a b : Time} :
    IsOpen {w : C(Window a b, ℝ) | ∀ t, 0 < w t} := by
  convert ContinuousMap.isOpen_setOfPred_mapsTo
    (isCompact_univ : IsCompact (univ : Set (Window a b))) (isOpen_Ioi (a := (0 : ℝ))) using 1
  ext w
  simp [mapsTo_univ_iff]

private def glRawWall (p : Path UpsilonPlus) (i : ℕ) (a b : Time) :
    C(Window a b, ℝ) :=
  ⟨fun t => (p t.val).val.1 i,
    (glPositiveCoordinate i).continuous.comp (p.continuous.comp continuous_subtype_val)⟩

theorem measurable_glGibbsWall_exterior {l k : ℕ} {a b : Time} {i : ℕ}
    (hi : i < l ∨ l + k ≤ i) :
    Measurable[external l k a b] (fun p => glGibbsWall p i a b) := by
  let : MeasurableSpace (Path UpsilonPlus) := external l k a b
  have hc (t : Window a b) :
      Measurable (fun p : Path UpsilonPlus => (p t.val).val.1 i) :=
    measurable_glGibbsExteriorCoordinate ⟨(i, t.val), fun h => by
      rcases hi with h' | h'
      · exact (not_le_of_gt h') h.1
      · exact (not_lt_of_ge h') h.2.1⟩
  have hR : Measurable (fun p => glRawWall p i a b) :=
    ContinuousMap.measurable_iff_eval.mpr hc
  let U : Set (Path UpsilonPlus) := {p | ∀ t : Window a b, 0 < (p t.val).val.1 i}
  have hU : MeasurableSet U := isOpen_gibbsPositivePath.measurableSet.preimage hR
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have he : (fun p => glGibbsWall p i a b t) =
      U.indicator (fun p => logCoordinate p i t.val) := by
    funext p
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp, glGibbsWall_apply hp]
    · rw [indicator_of_notMem hp]
      have hnot : p ∉ positiveLogWindowDomain i 1 a b := by
        intro h
        apply hp
        intro s
        simpa using h (0 : Fin 1) s
      simp [glGibbsWall, positiveLogWindow, hnot]
  rw [he]
  exact (Real.measurable_log.comp (hc t)).indicator hU

/-- The avoiding event on the ambient path space uses totalized logged walls.
It agrees with the paper's event whenever the walls are positive. -/
def glGibbsLoggedAvoiding (p : Path UpsilonPlus) (l k : ℕ) (a b : Time) :
    Set (BridgePaths a b k) :=
  {q | bridgeStrictAvoidance (glGibbsWall p (l+k) a b)
    (if l = 0 then none else some (glGibbsWall p (l-1) a b)) q}

theorem measurableSet_glGibbsLoggedAvoiding (p : Path UpsilonPlus) (l k : ℕ) (a b : Time) :
    MeasurableSet (glGibbsLoggedAvoiding p l k a b) :=
  (isOpen_bridgeStrictAvoidance _ _).measurableSet

private theorem measurableSet_glGibbsLoggedAvoiding_joint (l k : ℕ) (a b : Time) :
    @MeasurableSet (Path UpsilonPlus × BridgePaths a b k)
      (@Prod.instMeasurableSpace _ _ (external l k a b) inferInstance)
      {w | w.2 ∈ glGibbsLoggedAvoiding w.1 l k a b} := by
  let : MeasurableSpace (Path UpsilonPlus) := external l k a b
  let X := Path UpsilonPlus × BridgePaths a b k
  have hq (i : Fin k) : Measurable (fun w : X => w.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hp {g : X → C(Window a b, ℝ)} (hg : Measurable g) :
      MeasurableSet {w : X | ∀ t, 0 < g w t} :=
    isOpen_gibbsPositivePath.measurableSet.preimage hg
  have h₁ : MeasurableSet {w : X | ∀ (i j : Fin k), i < j → ∀ t, w.2 j t < w.2 i t} := by
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i < j
    · simpa only [hij, forall_const, Pi.sub_apply, Function.comp_apply, ContinuousMap.sub_apply, sub_pos] using
        hp ((hq i).sub (hq j))
    · simp [hij]
  have h₂ : MeasurableSet {w : X | ∀ (i : Fin k) t, glGibbsWall w.1 (l+k) a b t < w.2 i t} := by
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    simpa only [Pi.sub_apply, Function.comp_apply, ContinuousMap.sub_apply, sub_pos] using hp ((hq i).sub
      ((measurable_glGibbsWall_exterior (l := l) (k := k) (Or.inr le_rfl)).comp measurable_fst))
  by_cases hl : l = 0
  · convert h₁.inter h₂ using 1
    ext w
    change bridgeStrictAvoidance (glGibbsWall w.1 (l+k) a b)
      (if l = 0 then none else some (glGibbsWall w.1 (l-1) a b)) w.2 ↔
      (∀ (i j : Fin k), i < j → ∀ t, w.2 j t < w.2 i t) ∧
      (∀ (i : Fin k) t, glGibbsWall w.1 (l+k) a b t < w.2 i t)
    simp [bridgeStrictAvoidance, hl]
  · have h₃ : MeasurableSet {w : X | ∀ (i : Fin k) t, w.2 i t < glGibbsWall w.1 (l-1) a b t} := by
      rw [ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      simpa only [Pi.sub_apply, Function.comp_apply, ContinuousMap.sub_apply, sub_pos] using hp
        (((measurable_glGibbsWall_exterior (l := l) (k := k) (Or.inl (by omega : l-1 < l))).comp
          measurable_fst).sub (hq i))
    convert h₁.inter (h₂.inter h₃) using 1
    ext w
    change bridgeStrictAvoidance (glGibbsWall w.1 (l+k) a b)
      (if l = 0 then none else some (glGibbsWall w.1 (l-1) a b)) w.2 ↔
      (∀ (i j : Fin k), i < j → ∀ t, w.2 j t < w.2 i t) ∧
      (∀ (i : Fin k) t, glGibbsWall w.1 (l+k) a b t < w.2 i t) ∧
      (∀ (i : Fin k) t, w.2 i t < glGibbsWall w.1 (l-1) a b t)
    simp [bridgeStrictAvoidance, hl]

private def glReferenceBridgeMap (l k : ℕ) (a b : Time) :
    Path UpsilonPlus × (Fin k → Path ℝ) → BridgePaths a b k :=
  fun z i => brownianBridge a b (logCoordinate z.1 (l+i.val) a)
    (logCoordinate z.1 (l+i.val) b) (z.2 i)

private theorem measurable_glReferenceBridgeMap (l k : ℕ) (a b : Time) :
    @Measurable _ _ (@Prod.instMeasurableSpace _ _ (external l k a b) inferInstance)
      inferInstance (glReferenceBridgeMap l k a b) := by
  let : MeasurableSpace (Path UpsilonPlus) := external l k a b
  apply Measurable.of_eval
  intro i
  have ha : Measurable (fun p => logCoordinate p (l+i.val) a) :=
    Real.measurable_log.comp (measurable_glGibbsExteriorCoordinate
      ⟨(l+i.val, a), fun h => lt_irrefl a h.2.2.1⟩)
  have hb : Measurable (fun p => logCoordinate p (l+i.val) b) :=
    Real.measurable_log.comp (measurable_glGibbsExteriorCoordinate
      ⟨(l+i.val, b), fun h => lt_irrefl b h.2.2.2⟩)
  exact (continuous_brownianBridge_data a b).measurable.comp
    (((ha.comp measurable_fst).prodMk (hb.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

private def glReferenceBridgeKernel (l k : ℕ) (a b : Time) :
    @Kernel (Path UpsilonPlus) (BridgePaths a b k) (external l k a b) inferInstance := by
  letI : MeasurableSpace (Path UpsilonPlus) := external l k a b
  exact (Kernel.id.prod (Kernel.const _ (Measure.pi fun _ : Fin k =>
    (interiorBridgeWienerLaw : Measure (Path ℝ))))).map (glReferenceBridgeMap l k a b)

private theorem glReferenceBridgeKernel_apply (l k : ℕ) (a b : Time) (p : Path UpsilonPlus) :
    glReferenceBridgeKernel l k a b p = bridgeLaw interiorBridgeWienerLaw p l k a b := by
  let : MeasurableSpace (Path UpsilonPlus) := external l k a b
  let Q := Measure.pi fun _ : Fin k => (interiorBridgeWienerLaw : Measure (Path ℝ))
  let M := glReferenceBridgeMap l k a b
  have hM := measurable_glReferenceBridgeMap l k a b
  ext s hs
  change (Kernel.map (Kernel.id.prod (Kernel.const _ Q)) M) p s =
    Q.map (fun u => M (p, u)) s
  have hMp : Measurable (fun u => M (p, u)) :=
    hM.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply' _ hM _ hs, Kernel.id_prod_apply' _ _ (hs.preimage hM),
    Kernel.const_apply, Measure.map_apply hMp hs]
  rfl

private instance glReferenceBridgeKernel_isMarkov (l k : ℕ) (a b : Time) :
    IsMarkovKernel (glReferenceBridgeKernel l k a b) := by
  constructor
  intro p
  rw [glReferenceBridgeKernel_apply]
  unfold bridgeLaw bridges
  have hM := measurable_glReferenceBridgeMap l k a b
  have hMp : Measurable (fun u => glReferenceBridgeMap l k a b (p, u)) :=
    hM.comp (measurable_const.prodMk measurable_id)
  constructor
  change ((Measure.pi fun _ : Fin k => (interiorBridgeWienerLaw : Measure (Path ℝ))).map
    (fun u => glReferenceBridgeMap l k a b (p, u))) univ = 1
  rw [Measure.map_apply hMp MeasurableSet.univ, preimage_univ, measure_univ]

private def glGibbsSurvivalIndicator (l k : ℕ) (a b : Time) :
    Path UpsilonPlus × BridgePaths a b k → ℝ≥0∞ :=
  {w | w.2 ∈ glGibbsLoggedAvoiding w.1 l k a b}.indicator 1

private theorem measurable_glGibbsSurvivalIndicator (l k : ℕ) (a b : Time) :
    @Measurable _ _ (@Prod.instMeasurableSpace _ _ (external l k a b) inferInstance)
      inferInstance (glGibbsSurvivalIndicator l k a b) :=
  measurable_const.indicator (measurableSet_glGibbsLoggedAvoiding_joint l k a b)

private theorem glGibbsSurvivalIndicator_section (l k : ℕ) (a b : Time)
    (p : Path UpsilonPlus) :
    (fun q => glGibbsSurvivalIndicator l k a b (p, q)) =
      (glGibbsLoggedAvoiding p l k a b).indicator 1 := by
  funext q
  rfl

/-- The bridge reference law conditioned on the logged corridor, as a
kernel on the exterior σ-algebra. At a zero survival mass it is zero. -/
def glGibbsConditionalKernel (l k : ℕ) (a b : Time) :
    @Kernel (Path UpsilonPlus) (BridgePaths a b k) (external l k a b) inferInstance :=
  (glReferenceBridgeKernel l k a b).withDensity (fun p q =>
    glGibbsSurvivalIndicator l k a b (p, q) /
      ∫⁻ z, glGibbsSurvivalIndicator l k a b (p, z) ∂glReferenceBridgeKernel l k a b p)

private theorem measurable_glGibbsConditionalDensity (l k : ℕ) (a b : Time) :
    @Measurable _ _ (@Prod.instMeasurableSpace _ _ (external l k a b) inferInstance) inferInstance
      (fun w => glGibbsSurvivalIndicator l k a b w /
        ∫⁻ z, glGibbsSurvivalIndicator l k a b (w.1, z) ∂glReferenceBridgeKernel l k a b w.1) :=
  (measurable_glGibbsSurvivalIndicator l k a b).div
    (((measurable_glGibbsSurvivalIndicator l k a b).lintegral_kernel_prod_right'
      (κ := glReferenceBridgeKernel l k a b)).comp measurable_fst)

theorem glGibbsConditionalKernel_apply (l k : ℕ) (a b : Time) (p : Path UpsilonPlus) :
    glGibbsConditionalKernel l k a b p =
      cond (bridgeLaw interiorBridgeWienerLaw p l k a b) (glGibbsLoggedAvoiding p l k a b) := by
  have hs := measurableSet_glGibbsLoggedAvoiding p l k a b
  rw [glGibbsConditionalKernel, Kernel.withDensity_apply _ (measurable_glGibbsConditionalDensity l k a b),
    glReferenceBridgeKernel_apply, glGibbsSurvivalIndicator_section, lintegral_indicator_one hs]
  unfold ProbabilityTheory.cond
  rw [← withDensity_const, ← withDensity_indicator hs]
  congr 1
  funext q
  change (glGibbsLoggedAvoiding p l k a b).indicator (1 : BridgePaths a b k → ℝ≥0∞) q /
      (bridgeLaw interiorBridgeWienerLaw p l k a b (glGibbsLoggedAvoiding p l k a b)) =
    _
  by_cases hq : q ∈ glGibbsLoggedAvoiding p l k a b <;> simp [hq, div_eq_mul_inv]

theorem glGibbsConditionalKernel_univ_le_one (l k : ℕ) (a b : Time) (p : Path UpsilonPlus) :
    glGibbsConditionalKernel l k a b p univ ≤ 1 := by
  rw [glGibbsConditionalKernel_apply]
  let μ := bridgeLaw interiorBridgeWienerLaw p l k a b
  let S := glGibbsLoggedAvoiding p l k a b
  let : IsFiniteMeasure μ := by
    unfold μ bridgeLaw bridges
    infer_instance
  change cond μ S univ ≤ 1
  by_cases h : μ S = 0
  · simp [ProbabilityTheory.cond, h, Measure.restrict_eq_zero.mpr h]
  · let := cond_isProbabilityMeasure h
    rw [measure_univ]

instance glGibbsConditionalKernel_isFinite (l k : ℕ) (a b : Time) :
    IsFiniteKernel (glGibbsConditionalKernel l k a b) :=
  ⟨⟨1, ENNReal.one_lt_top, glGibbsConditionalKernel_univ_le_one l k a b⟩⟩

theorem measurable_glGibbsConditionalIntegral (l k : ℕ) (a b : Time)
    {f : BridgePaths a b k → ℝ} (hf : Measurable f) :
    Measurable[external l k a b] (fun p => ∫ q, f q ∂glGibbsConditionalKernel l k a b p) :=
  (hf.stronglyMeasurable.integral_kernel (κ := glGibbsConditionalKernel l k a b)).measurable

theorem norm_glGibbsConditionalIntegral_le (l k : ℕ) (a b : Time)
    {f : BridgePaths a b k → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ q, ‖f q‖ ≤ C)
    (p : Path UpsilonPlus) :
    ‖∫ q, f q ∂glGibbsConditionalKernel l k a b p‖ ≤ C := by
  calc
    _ ≤ C * (glGibbsConditionalKernel l k a b p).real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ hf)
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by
      unfold Measure.real
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using glGibbsConditionalKernel_univ_le_one l k a b p)) hC
    _ = C := mul_one C

theorem glGibbsConditionalKernel_eq_of_strict (l k : ℕ) (a b : Time)
    (p : Path UpsilonPlus) (hp : ∀ t : Time, strictPositive (p t).val.1) :
    glGibbsConditionalKernel l k a b p =
      cond (bridgeLaw interiorBridgeWienerLaw p l k a b) (avoiding p l k a b) := by
  rw [glGibbsConditionalKernel_apply]
  congr 1
  ext z
  exact glGibbsStrictAvoidance_iff p l k a b (fun t => (hp t.val).2) z

end GLNSpde
