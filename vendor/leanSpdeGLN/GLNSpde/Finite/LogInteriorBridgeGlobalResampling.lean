module

public import GLNSpde.Finite.LogInteriorBridgeGlobalLocal
import Mathlib.Probability.Martingale.Convergence

/-! Exhaustion of the full exterior sigma algebra gives the global finite
GL Gibbs conditional expectation from its checked finite-window laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology
namespace GLNSpde
open Draft
variable {n : ℕ}

theorem globalInteriorBridgeReconstruction_actual (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) (p : LogRowPath n) :
    interiorGLBridgeReconstruction θ x S a
      (globalInteriorBridgeFullExterior θ x S a b p, globalInteriorBridgeResidual θ x S a b p) = p := by
  unfold interiorGLBridgeReconstruction globalInteriorBridgeFullExterior globalInteriorBridgeResidual
  rw [show interiorBridgeReconstructRow S a
      (interiorBridgeErasedRow S a b (interiorGLBrownianCoordinates θ x p),
        fun i => interiorBridgeResidualPath a b
          (fun q : LogRowPath n => interiorGLBrownianCoordinates θ x q i.val) p) =
      interiorGLBrownianCoordinates θ x p from
        interiorBridgeReconstructRow_actual S a b
          (fun i (q : LogRowPath n) => interiorGLBrownianCoordinates θ x q i) p]
  exact interiorGLRowFromBrownian_inverse θ x p

theorem interiorBridgeSelectedWindow_clip_exterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b H : Time} (hbH : b ≤ H)
    (e : Fin n → Path ℝ) (r : S → Path ℝ) :
    interiorBridgeSelectedWindow S a b
        (interiorGLBridgeReconstruction θ x S a (clipInteriorBridgeExterior H e, r)) =
      interiorBridgeSelectedWindow S a b (interiorGLBridgeReconstruction θ x S a (e, r)) := by
  funext i
  ext t
  exact congrFun (interiorGLBridgeReconstruction_clip_exterior θ x S a H e r (t.property.2.trans hbH)) i.val

def globalInteriorExteriorFiltration (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n))
    (a b : Time) : Filtration ℕ (inferInstance : MeasurableSpace (LogRowPath n)) where
  seq k := MeasurableSpace.comap (globalInteriorBridgeExterior θ x S a b (b + k)) inferInstance
  mono' := by
    intro k m hkm
    apply MeasurableSpace.comap_le_comap_of_eq_comp (clipInteriorBridgeExterior (b + k))
      (measurable_clipInteriorBridgeExterior (b + k))
    funext p i
    ext t
    simp only [Function.comp_apply, globalInteriorBridgeExterior, clipInteriorBridgeExterior,
      clipContinuousPath_apply]
    have hnat : (k : Time) ≤ m := by exact_mod_cast hkm
    have hle : b + (k : Time) ≤ b + (m : Time) := add_le_add le_rfl hnat
    rw [min_eq_left ((min_le_right t (b + k)).trans hle)]
  le' k := (measurable_globalInteriorBridgeExterior θ x S a b (b + k)).comap_le

theorem globalInteriorExteriorFiltration_iSup (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) :
    (⨆ k, globalInteriorExteriorFiltration θ x S a b k) =
      MeasurableSpace.comap (globalInteriorBridgeFullExterior θ x S a b) inferInstance := by
  apply le_antisymm
  · apply iSup_le
    intro k
    exact MeasurableSpace.comap_le_comap_of_eq_comp (clipInteriorBridgeExterior (b + k))
      (measurable_clipInteriorBridgeExterior (b + k)) rfl
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    obtain ⟨k, hk⟩ := exists_nat_ge t
    apply le_iSup_of_le k
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun e : Fin n → Path ℝ => e i t)
      ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
    funext p
    change globalInteriorBridgeFullExterior θ x S a b p i t =
      globalInteriorBridgeFullExterior θ x S a b p i (min t (b + k))
    rw [min_eq_left (hk.trans (le_add_of_nonneg_left bot_le))]

/-- Every finite exterior horizon already gives the same local resampling
expectation for a selected window test. -/
theorem globalInteriorBridge_window_condExp (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H)
    (f : (S → C(Window a b, ℝ)) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ q, ‖f q‖ ≤ C) :
    let X := globalInteriorBridgeFullExterior θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    (globalLogDoobLaw θ x)[fun p => f (interiorBridgeSelectedWindow S a b p) |
      MeasurableSpace.comap (globalInteriorBridgeExterior θ x.val S a b H) inferInstance] =ᵐ[
        globalLogDoobLaw θ x] fun p =>
      ∫ r, f (interiorBridgeSelectedWindow S a b (interiorGLBridgeReconstruction θ x.val S a (X p, r)))
        ∂((μ {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
          μ.restrict {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b}) := by
  let X := globalInteriorBridgeExterior θ x.val S a b H
  let Y := globalInteriorBridgeResidual θ x.val S a b
  let F : (Fin n → Path ℝ) × (S → Path ℝ) → ℝ := fun q =>
    f (interiorBridgeSelectedWindow S a b (interiorGLBridgeReconstruction θ x.val S a q))
  have hX := measurable_globalInteriorBridgeExterior θ x.val S a b H
  have hY := measurable_globalInteriorBridgeResidual θ x.val S a b
  have hi : Integrable F ((globalLogDoobLaw θ x).map (fun p => (X p, Y p))) :=
    (integrable_const C).mono' (hf.comp ((measurable_interiorBridgeSelectedWindow S a b).comp
      (measurable_interiorGLBridgeReconstruction θ x.val S a))).aestronglyMeasurable
        (ae_of_all _ fun q => hC _)
  have h := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hi
  have hc := globalInteriorBridge_local_condDistrib θ x S hab hbH
  have he (p : LogRowPath n) : F (X p, Y p) = f (interiorBridgeSelectedWindow S a b p) := by
    unfold F
    rw [show X p = clipInteriorBridgeExterior H (globalInteriorBridgeFullExterior θ x.val S a b p) from rfl,
      interiorBridgeSelectedWindow_clip_exterior θ x.val S hbH,
      globalInteriorBridgeReconstruction_actual]
  have hfun : (fun p => F (X p, Y p)) = fun p => f (interiorBridgeSelectedWindow S a b p) := funext he
  rw [hfun] at h
  filter_upwards [h, ae_of_ae_map hX.aemeasurable hc] with p hp hcp
  rw [hcp] at hp
  have hevent := interiorGLBridgeLocalSurvival_clip θ x.val S (a := a) hbH
    (globalInteriorBridgeFullExterior θ x.val S a b p)
  change _ = _ at hevent
  change _ = ∫ r, F (globalInteriorBridgeFullExterior θ x.val S a b p, r) ∂_
  rw [show globalInteriorBridgeExterior θ x.val S a b H p =
      clipInteriorBridgeExterior H (globalInteriorBridgeFullExterior θ x.val S a b p) from rfl,
    hevent] at hp
  refine hp.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro r
  exact congrArg f (interiorBridgeSelectedWindow_clip_exterior θ x.val S hbH _ r)

/-- The actual global strict GL log law has the finite-block resampling
identity given the full unbounded-time exterior sigma algebra. -/
theorem globalInteriorBridge_fullExterior_condExp (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b : Time} (hab : a < b)
    (f : (S → C(Window a b, ℝ)) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ q, ‖f q‖ ≤ C) :
    let X := globalInteriorBridgeFullExterior θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    (globalLogDoobLaw θ x)[fun p => f (interiorBridgeSelectedWindow S a b p) |
      MeasurableSpace.comap X inferInstance] =ᵐ[globalLogDoobLaw θ x] fun p =>
      ∫ r, f (interiorBridgeSelectedWindow S a b (interiorGLBridgeReconstruction θ x.val S a (X p, r)))
        ∂((μ {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
          μ.restrict {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b}) := by
  let G := globalInteriorExteriorFiltration θ x.val S a b
  let g : LogRowPath n → ℝ := fun p => f (interiorBridgeSelectedWindow S a b p)
  let K : LogRowPath n → ℝ := fun p =>
    ∫ r, f (interiorBridgeSelectedWindow S a b (interiorGLBridgeReconstruction θ x.val S a
      (globalInteriorBridgeFullExterior θ x.val S a b p, r)))
      ∂((((constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b))
        {r | (globalInteriorBridgeFullExterior θ x.val S a b p, r) ∈
          interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
        ((constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)).restrict
          {r | (globalInteriorBridgeFullExterior θ x.val S a b p, r) ∈
            interiorGLBridgeLocalSurvival θ x.val S a b})
  have hfinite (k : ℕ) : (globalLogDoobLaw θ x)[g | G k] =ᵐ[globalLogDoobLaw θ x] K :=
    globalInteriorBridge_window_condExp θ x S hab (le_add_of_nonneg_right bot_le) f hf C hC
  have hlim := MeasureTheory.tendsto_ae_condExp (μ := globalLogDoobLaw θ x) (ℱ := G) g
  filter_upwards [ae_all_iff.mpr hfinite, hlim] with p hp hplim
  have hconst : Tendsto (fun k => ((globalLogDoobLaw θ x)[g | G k]) p) atTop (𝓝 (K p)) :=
    (tendsto_const_nhds (x := K p)).congr (fun k => (hp k).symm)
  have he := tendsto_nhds_unique hplim hconst
  simpa only [G, globalInteriorExteriorFiltration_iSup] using he

end GLNSpde
