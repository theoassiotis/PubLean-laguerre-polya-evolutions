module

public import GLNSpde.Finite.LogInteriorBridgeResampling

/-! Removing the already fixed exterior survival event leaves exactly
avoidance on the resampling window. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

def interiorBridgeResidualSupport (S : Set (Fin n)) (L : Time) : Set (S → Path ℝ) :=
  {r | ∀ i, r i 0 = 0 ∧ ∀ u, L ≤ u → r i u = 0}

theorem measurableSet_interiorBridgeResidualSupport (S : Set (Fin n)) (L : Time) :
    MeasurableSet (interiorBridgeResidualSupport S L) := by
  apply IsClosed.measurableSet
  change IsClosed {r : S → Path ℝ | ∀ i, r i 0 = 0 ∧ ∀ u, L ≤ u → r i u = 0}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  have hzero : IsClosed {r : S → Path ℝ | r i 0 = 0} :=
    isClosed_eq ((continuous_eval_const 0).comp (continuous_apply i)) continuous_const
  have htail : IsClosed {r : S → Path ℝ | ∀ u, L ≤ u → r i u = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_eval_const u).comp (continuous_apply i)) continuous_const
  exact hzero.inter htail

theorem constructedInteriorBridgeResidual_ae_support (S : Set (Fin n))
    {a b : Time} (hab : a < b) :
    ∀ᵐ r ∂(constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b),
      r ∈ interiorBridgeResidualSupport S (b - a) := by
  apply (ae_map_iff (measurable_constructedInteriorBridgeResidual S a b).aemeasurable
    (measurableSet_interiorBridgeResidualSupport S (b - a))).mpr
  apply ae_of_all
  intro ω i
  exact ⟨interiorBridgeResidual_zero hab.le _ ω,
    fun u hu => interiorBridgeResidual_of_ge hab _ ω hu⟩

def interiorGLBridgeLocalSurvival (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) :
    Set ((Fin n → Path ℝ) × (S → Path ℝ)) :=
  {q | ∀ t ∈ Icc a b, StrictMono (interiorGLBridgeReconstruction θ x S a q t)}

theorem measurableSet_interiorGLBridgeLocalSurvival (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) :
    MeasurableSet (interiorGLBridgeLocalSurvival θ x S a b) := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) (Y := Fin n → ℝ)
    (K := Icc a b) isCompact_Icc (isOpen_strictChamber n)).measurableSet
  exact h.preimage (measurable_interiorGLBridgeReconstruction θ x S a)

/-- The fixed exterior is strictly ordered on its two retained time pieces. -/
def interiorGLBridgeGoodExterior (θ : ℝ) (x : Fin n → ℝ) (a b H : Time) :
    Set (Fin n → Path ℝ) :=
  {e | ∀ t ∈ Icc 0 a ∪ Icc b H, StrictMono (interiorGLRowFromBrownian θ x e t)}

theorem measurableSet_interiorGLBridgeGoodExterior (θ : ℝ) (x : Fin n → ℝ)
    (a b H : Time) :
    MeasurableSet (interiorGLBridgeGoodExterior θ x a b H) := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) (Y := Fin n → ℝ)
    (K := Icc 0 a ∪ Icc b H) (isCompact_Icc.union isCompact_Icc)
      (isOpen_strictChamber n)).measurableSet
  exact h.preimage (measurable_interiorGLRowFromBrownian θ x)

theorem interiorGLRowFromBrownian_erased_of_exterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b : Time} (hab : a < b)
    (p : Fin n → Path ℝ) {t : Time} (ht : t ≤ a ∨ b ≤ t) :
    interiorGLRowFromBrownian θ x (interiorBridgeErasedRow S a b p) t =
      interiorGLRowFromBrownian θ x p t := by
  classical
  funext i
  change _ + interiorBridgeErasedRow S a b p i t = _ + p i t
  congr 1
  by_cases hi : i ∈ S
  · simp only [interiorBridgeErasedRow, ite_eq_left hi]
    exact ht.elim (fun h => interiorBridgeErasedPath_of_le hab.le _ h)
      (fun h => interiorBridgeErasedPath_of_ge hab _ h)
  · simp [interiorBridgeErasedRow, hi]

theorem constructedInteriorBridgeExterior_ae_good (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    ∀ᵐ e ∂(constructedLogDoobMeasure θ x H).map (constructedInteriorBridgeExterior S a b),
      e ∈ interiorGLBridgeGoodExterior θ x.val a b H := by
  apply (ae_map_iff (measurable_constructedInteriorBridgeExterior S a b).aemeasurable
    (measurableSet_interiorGLBridgeGoodExterior θ x.val a b H)).mpr
  filter_upwards [constructedLogDoobMeasure_ae_strictMono θ x H] with ω hω
  intro t ht
  change StrictMono (interiorGLRowFromBrownian θ x.val
    (interiorBridgeErasedRow S a b (fun i => constructedLogDriverPath n i ω)) t)
  rcases ht with ht | ht
  · rw [interiorGLRowFromBrownian_erased_of_exterior θ x.val S hab _ (Or.inl ht.2)]
    exact hω t (ht.2.trans (hab.le.trans hbH))
  · rw [interiorGLRowFromBrownian_erased_of_exterior θ x.val S hab _ (Or.inr ht.1)]
    exact hω t ht.2

theorem interiorGLBridgeReconstruction_of_exterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b : Time} (e : Fin n → Path ℝ) (r : S → Path ℝ)
    (hr : r ∈ interiorBridgeResidualSupport S (b - a))
    {t : Time} (ht : t ≤ a ∨ b ≤ t) :
    interiorGLBridgeReconstruction θ x S a (e, r) t =
      interiorGLRowFromBrownian θ x e t := by
  classical
  funext i
  change _ + interiorBridgeReconstructRow S a (e, r) i t = _ + e i t
  congr 1
  by_cases hi : i ∈ S
  · simp only [interiorBridgeReconstructRow, dite_eq_left hi, ContinuousMap.coe_mk]
    have hz : r ⟨i, hi⟩ (t - a) = 0 := by
      rcases ht with ht | ht
      · rw [tsub_eq_zero_of_le ht]
        exact (hr ⟨i, hi⟩).1
      · exact (hr ⟨i, hi⟩).2 _ (tsub_le_tsub_right ht a)
    rw [hz, add_zero]
  · simp [interiorBridgeReconstructRow, hi]

/-- For a fixed admissible exterior, full-horizon survival and local-window
survival agree for every reference bridge in its actual support. -/
theorem interiorGLBridgeSurvival_iff_local (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b H : Time} (hbH : b ≤ H)
    (e : Fin n → Path ℝ) (he : e ∈ interiorGLBridgeGoodExterior θ x a b H)
    (r : S → Path ℝ) (hr : r ∈ interiorBridgeResidualSupport S (b - a)) :
    (e, r) ∈ interiorGLBridgeSurvival θ x S a H ↔
      (e, r) ∈ interiorGLBridgeLocalSurvival θ x S a b := by
  constructor
  · intro h t ht
    exact h t (ht.2.trans hbH)
  · intro h t ht
    by_cases hta : t ≤ a
    · rw [interiorGLBridgeReconstruction_of_exterior θ x S e r hr (Or.inl hta)]
      exact he t (Or.inl ⟨bot_le, hta⟩)
    · by_cases hbt : b ≤ t
      · rw [interiorGLBridgeReconstruction_of_exterior θ x S e r hr (Or.inr hbt)]
        exact he t (Or.inr ⟨hbt, ht⟩)
      · exact h t ⟨le_of_not_ge hta, le_of_not_ge hbt⟩

/-- Local avoidance can replace horizon survival in the actual finite-block
conditional bridge law. -/
theorem constructedLogDoobMeasure_interior_local_condDistrib (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    condDistrib Y X Q =ᵐ[Q.map X]
      (fun e => (μ {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
        μ.restrict {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b}) := by
  dsimp only
  filter_upwards [constructedLogDoobMeasure_interior_bridge_condDistrib θ x S hab hbH,
    constructedInteriorBridgeExterior_ae_good θ x S hab hbH] with e hcond he
  have hae : {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H} =ᵐ[
      (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)]
      {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b} := by
    filter_upwards [constructedInteriorBridgeResidual_ae_support S hab] with r hr
    exact propext (interiorGLBridgeSurvival_iff_local θ x.val S hbH e he r hr)
  rw [hcond, measure_congr hae, Measure.restrict_congr_set hae]

/-- Positivity holds for the local avoidance normalization under the actual
exterior marginal. -/
theorem constructedLogDoobMeasure_interior_local_survival_nonzero (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    ∀ᵐ e ∂Q.map X, μ {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b} ≠ 0 := by
  dsimp only
  filter_upwards [constructedLogDoobMeasure_interior_local_condDistrib θ x S hab hbH] with e he
  intro hz
  have hzero : ((constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)).restrict
      {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b} = 0 :=
    Measure.restrict_eq_zero.mpr hz
  have hmass := congrArg (fun μ => μ Set.univ) he
  rw [hzero, smul_zero] at hmass
  have hmass' : (1 : ℝ≥0∞) = 0 := by simpa using hmass
  exact one_ne_zero hmass'

/-- Actual finite-horizon Gibbs resampling on an arbitrary deterministic
window, expressed through the full exterior of the logarithmic paths and
the local nonintersection event. -/
theorem constructedLogDoobMeasure_interior_local_condExp (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H)
    (f : LogRowPath n → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    Q[fun ω => f (constructedIndependentLogBrownianPath θ x.val ω) |
      MeasurableSpace.comap (constructedInteriorLogExterior θ x.val S a b) inferInstance] =ᵐ[Q]
        fun ω => ∫ r, f (interiorGLBridgeReconstruction θ x.val S a (X ω, r))
          ∂((μ {r | (X ω, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
            μ.restrict {r | (X ω, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b}) := by
  let X := constructedInteriorBridgeExterior S a b
  let Y := constructedInteriorBridgeResidual S a b
  let Q := constructedLogDoobMeasure θ x H
  let F : (Fin n → Path ℝ) × (S → Path ℝ) → ℝ :=
    fun q => f (interiorGLBridgeReconstruction θ x.val S a q)
  have hX : Measurable X := measurable_constructedInteriorBridgeExterior S a b
  have hY : Measurable Y := measurable_constructedInteriorBridgeResidual S a b
  have hi : Integrable F (Q.map (fun ω => (X ω, Y ω))) :=
    (integrable_const C).mono' (hf.comp
      (measurable_interiorGLBridgeReconstruction θ x.val S a)).aestronglyMeasurable
        (ae_of_all _ fun q => hC _)
  have h := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hi
  have hc := constructedLogDoobMeasure_interior_local_condDistrib θ x S hab hbH
  rw [← constructedInteriorBridgeExterior_comap_eq_logExterior θ x.val S hab]
  filter_upwards [h, ae_of_ae_map hX.aemeasurable hc] with ω hω hcω
  rw [hcω] at hω
  simpa only [F, X, Y, interiorGLBridgeReconstruction_actual θ x.val S a b] using hω

end GLNSpde
