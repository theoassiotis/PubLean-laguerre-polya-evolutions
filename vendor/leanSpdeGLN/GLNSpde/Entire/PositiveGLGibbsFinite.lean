import GLNSpde.Entire.PositiveGLGibbsFiniteBridge
import GLNSpde.Entire.PositiveGLGibbsFiniteCarrier
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The actual finite Gibbs identity in the coordinates and literal
exterior sigma-algebra of the receiving enhanced path space. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

private theorem positiveLogWindow_glFiniteEnhancedOfStrictLog {n l k : ℕ}
    (hrank : l+k < n) (hmk : n-(l+k)+k ≤ n) (a b : Time) (ω : StrictLogPathSpace n) :
    positiveLogWindow l k a b (glFiniteEnhancedOfStrictLog ω) =
      reverseShiftBridgeBlock (Real.log n) (interiorBridgeBlockWindow hmk a b ω.val) := by
  funext i
  apply ContinuousMap.ext
  intro t
  have hp : glFiniteEnhancedOfStrictLog ω ∈ positiveLogWindowDomain l k a b :=
    fun j s => glFiniteEnhancedOfStrictLog_coord_pos ω s.val (l+j.val) (by have := j.isLt; omega)
  have hi : l+i.val < n := by have := i.isLt; omega
  rw [positiveLogWindow_apply hp]
  change logCoordinate (glFiniteEnhancedOfStrictLog ω) (⟨l+i.val, hi⟩ : Fin n).val t.val = _
  rw [glFiniteEnhancedOfStrictLog_logCoord]
  change ω.val t.val (⟨l+i.val, hi⟩ : Fin n).rev - Real.log n =
    ω.val t.val (interiorBridgeBlockIndex hmk i.rev).val - Real.log n
  rw [show (interiorBridgeBlockIndex hmk i.rev).val = (⟨l+i.val, hi⟩ : Fin n).rev by
    simpa only [Fin.rev_rev] using congrArg Fin.rev (rev_interiorBridgeBlockIndex hrank.le hmk i)]

private theorem measurable_globalInteriorLogExterior {n : ℕ} (S : Set (Fin n)) (a b : Time) :
    Measurable (globalInteriorLogExterior S a b) :=
  Measurable.of_eval fun q =>
    (measurable_pi_apply q.val.1).comp (ContinuousMap.measurable_eval q.val.2)

/-- Proposition 2.16, finite input in the receiving coordinates. The test
of the exterior may depend measurably on every rank and every time outside
the open slab. Rows beyond the finite edge are padded with zeros. -/
theorem glFiniteEnhancedLaw_gibbs_test {n l k : ℕ} (θ : ℝ) (x : StrictWPlus n)
    (hrank : l+k < n) {a b : Time} (hab : a < b)
    (f : BridgePaths a b k → ℝ) (hf : Measurable f)
    (hfB : ∃ C : ℝ, ∀ q, ‖f q‖ ≤ C)
    (G : Path UpsilonPlus → ℝ) (hG : Measurable[external l k a b] G)
    (hGB : ∃ C : ℝ, ∀ p, ‖G p‖ ≤ C) :
    let ν : Measure (Path UpsilonPlus) := glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val)
    (∫ p, G p * f (positiveLogWindow l k a b p) ∂ν) =
      ∫ p, G p * (∫ q, f q ∂ProbabilityTheory.cond
        (bridgeLaw interiorBridgeWienerLaw p l k a b) (avoiding p l k a b)) ∂ν := by
  dsimp only
  let m := n-(l+k)
  have hmk : m+k ≤ n := by dsimp [m]; omega
  let S := interiorBridgeBlock n m k
  let z := (positiveLogChamberHomeomorph n).symm x
  have hx : expReverseRow z = x := (positiveLogChamberHomeomorph n).apply_symm_apply x
  let A := glFiniteEnhancedOfStrictLog (n := n)
  have hA : MeasurableEmbedding A := measurableEmbedding_glFiniteEnhancedOfStrictLog
  have hLaw : (strictLogPathMeasure θ z).map A =
      (glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val) : Measure (Path UpsilonPlus)) := by
    rw [← hx]
    exact glFiniteEnhancedOfStrictLog_law θ z
  obtain ⟨H, hH, hHE⟩ := glGibbsExteriorTest_lift hrank.le a b G hG
  obtain ⟨Cf, hCf⟩ := hfB
  obtain ⟨CG, hCG⟩ := hGB
  let f₀ := f ∘ reverseShiftBridgeBlock (Real.log n)
  have hf₀ : Measurable f₀ := hf.comp (measurable_reverseShiftBridgeBlock _)
  let F := f₀ ∘ interiorBridgeBlockWindow hmk a b
  let μ := globalLogDoobLaw θ z
  let mExt : MeasurableSpace (LogRowPath n) :=
    MeasurableSpace.comap (globalInteriorLogExterior S a b) MeasurableSpace.pi
  have hmExt : mExt ≤ ContinuousMap.measurableSpace :=
    (measurable_globalInteriorLogExterior S a b).comap_le
  have hHB : ∀ᵐ p ∂μ, ‖H p‖ ≤ CG := by
    filter_upwards [globalLogDoobLaw_strict θ z] with p hp
    have he := hHE (⟨p, hp⟩ : StrictLogPathSpace n)
    change ‖H (⟨p, hp⟩ : StrictLogPathSpace n).val‖ ≤ CG
    rw [he]
    exact hCG _
  have hF : Integrable F μ := by
    exact (integrable_const Cf).mono'
      (hf₀.comp (measurable_interiorBridgeBlockWindow hmk a b)).aestronglyMeasurable
      (ae_of_all _ fun p => hCf _)
  let X := globalInteriorBridgeFullExterior θ z.val S a b
  let ρ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
  let E (p : LogRowPath n) : Set (S → Path ℝ) :=
    {r | (X p, r) ∈ interiorGLBridgeBlockAvoidance hmk θ z.val a b}
  let Q (p : LogRowPath n) (r : S → Path ℝ) :=
    interiorBridgeBlockWindow hmk a b
      (interiorGLBridgeReconstruction θ z.val S a (X p, r))
  let R (p : LogRowPath n) := ∫ r, f₀ (Q p r) ∂ProbabilityTheory.cond ρ (E p)
  have hR : μ[F | mExt] =ᵐ[μ] R :=
    globalInteriorBridge_block_gibbs_condExp hmk θ z hab f₀ hf₀ Cf (fun q => hCf _)
  have hRaw : (∫ p, (H * F) p ∂μ) = ∫ p, (H * R) p ∂μ := by
    calc
      _ = ∫ p, (μ[H * F | mExt]) p ∂μ :=
        (integral_condExp (μ := μ) (f := H * F) hmExt).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [condExp_stronglyMeasurable_mul_of_bound hmExt
          hH.stronglyMeasurable hF CG hHB, hR] with p hp hRp
        exact hp.trans (congrArg (H p * ·) hRp)
  let T (p : Path UpsilonPlus) := ∫ q, f q ∂ProbabilityTheory.cond
    (bridgeLaw interiorBridgeWienerLaw p l k a b) (avoiding p l k a b)
  have hRT (ω : StrictLogPathSpace n) : R ω.val = T (A ω) := by
    let B := reverseShiftBridgeBlock (Real.log n) ∘ Q ω.val
    have hB : Measurable B := (measurable_reverseShiftBridgeBlock _).comp
      ((measurable_interiorBridgeBlockWindow hmk a b).comp
        ((measurable_interiorGLBridgeReconstruction θ z.val S a).comp
          (measurable_const.prodMk measurable_id)))
    have hMap : (ProbabilityTheory.cond ρ (E ω.val)).map B =
        ProbabilityTheory.cond (bridgeLaw interiorBridgeWienerLaw (A ω) l k a b)
          (avoiding (A ω) l k a b) :=
      finiteGibbsConditionalLaw_reverseShift hrank hmk θ z.val hab ω.val (A ω) (Real.log n)
        (fun i t => glFiniteEnhancedOfStrictLog_logCoord ω t i)
        (fun t => glFiniteEnhancedOfStrictLog_coord_pos ω t.val (l+k) hrank)
        (fun hl t => glFiniteEnhancedOfStrictLog_coord_pos ω t.val (l-1) (by omega))
    change (∫ r, f (B r) ∂ProbabilityTheory.cond ρ (E ω.val)) = T (A ω)
    unfold T
    rw [← hMap, integral_map hB.aemeasurable hf.aestronglyMeasurable]
  let emb := MeasurableEmbedding.subtype_coe (strictLogPathSet_measurable n)
  let mp := strictLogPathMeasure_preserving θ z
  change (∫ p, G p * f (positiveLogWindow l k a b p) ∂_) = ∫ p, G p * T p ∂_
  rw [← hLaw, hA.integral_map, hA.integral_map]
  calc
    _ = ∫ ω, (H * F) ω.val ∂strictLogPathMeasure θ z := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        change G (A ω) * f (positiveLogWindow l k a b (A ω)) = H ω.val * F ω.val
        rw [hHE, positiveLogWindow_glFiniteEnhancedOfStrictLog hrank hmk]
        rfl
    _ = ∫ p, H p * F p ∂μ := mp.integral_comp emb (H * F)
    _ = ∫ p, H p * R p ∂μ := hRaw
    _ = ∫ ω, (H * R) ω.val ∂strictLogPathMeasure θ z := (mp.integral_comp emb (H * R)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        change H ω.val * R ω.val = G (A ω) * T (A ω)
        rw [hHE, hRT]

end GLNSpde
