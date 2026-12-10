import GLNSpde.Entire.PositiveGLGibbsFiniteReindex
import GLNSpde.Entire.PositiveGLGibbsExteriorCoordinates
import GLNSpde.Boundary.PositiveOrbitalRecovery
import ISDE.Probability.PolishPath
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Transport from the genuinely strict finite log carrier to the enhanced
finite path, including the exact exterior sigma-algebra with zero padding. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory TopologicalSpace InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- The actual strict logarithmic carrier mapped to the normalized,
zero-padded enhanced finite path. -/
def glFiniteEnhancedOfStrictLog {n : ℕ} (ω : StrictLogPathSpace n) : Path UpsilonPlus :=
  glFiniteEnhancedPath (expReverseLogPath (strictLogPath ω))

theorem measurable_glFiniteEnhancedOfStrictLog {n : ℕ} :
    Measurable (glFiniteEnhancedOfStrictLog (n := n)) :=
  continuous_glFiniteEnhancedPath.measurable.comp ((measurable_expReverseLogPath n).comp
    strictLogPath_measurable)

theorem glFiniteEnhancedOfStrictLog_coord {n : ℕ} (ω : StrictLogPathSpace n)
    (t : Time) (i : ℕ) :
    (glFiniteEnhancedOfStrictLog ω t).val.1 i =
      if hi : i < n then Real.exp (ω.val t (⟨i, hi⟩ : Fin n).rev) / (n : ℝ) else 0 := by
  change zeroPad (scaledRow (expReverseRow (strictLogPathEval t ω)).val.val) i = _
  by_cases hi : i < n
  · simp only [zeroPad, dite_eq_left hi]
    rfl
  · simp only [zeroPad, dite_eq_right hi]

theorem glFiniteEnhancedOfStrictLog_coord_pos {n : ℕ} (ω : StrictLogPathSpace n)
    (t : Time) (i : ℕ) (hi : i < n) :
    0 < (glFiniteEnhancedOfStrictLog ω t).val.1 i := by
  rw [glFiniteEnhancedOfStrictLog_coord, dite_eq_left hi]
  exact div_pos (Real.exp_pos _) (by exact_mod_cast (Nat.zero_le i).trans_lt hi)

theorem glFiniteEnhancedOfStrictLog_logCoord {n : ℕ} (ω : StrictLogPathSpace n)
    (t : Time) (i : Fin n) :
    logCoordinate (glFiniteEnhancedOfStrictLog ω) i.val t = ω.val t i.rev - Real.log n := by
  unfold logCoordinate
  rw [glFiniteEnhancedOfStrictLog_coord, dite_eq_left i.isLt,
    Real.log_div (Real.exp_pos _).ne' (by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt |>.ne'),
    Real.log_exp]

theorem measurableEmbedding_glFiniteEnhancedOfStrictLog {n : ℕ} :
    MeasurableEmbedding (glFiniteEnhancedOfStrictLog (n := n)) := by
  let : PolishSpace (LogRowPath n) := ISDE.polishSpace_path _
  let : StandardBorelSpace (StrictLogPathSpace n) := (strictLogPathSet_measurable n).standardBorel
  let : PolishSpace (Path UpsilonPlus) := ISDE.polishSpace_path _
  apply measurable_glFiniteEnhancedOfStrictLog.measurableEmbedding
  intro ω η he
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  funext i
  have h := congrArg (fun p : Path UpsilonPlus => logCoordinate p i.rev.val t) he
  rw [glFiniteEnhancedOfStrictLog_logCoord, glFiniteEnhancedOfStrictLog_logCoord, Fin.rev_rev] at h
  exact sub_left_injective h

theorem glFiniteEnhancedOfStrictLog_law {n : ℕ} (θ : ℝ) (z : StrictY n) :
    (strictLogPathMeasure θ z).map glFiniteEnhancedOfStrictLog =
      (glFiniteEnhancedLaw (closedGLFiniteLaw θ (expReverseRow z).val) : Measure (Path UpsilonPlus)) := by
  rw [closedGLFiniteLaw_eq_strict]
  change (strictLogPathMeasure θ z).map glFiniteEnhancedOfStrictLog =
    ((strictLogPathMeasure θ ((positiveLogChamberHomeomorph n).symm (expReverseRow z))).map
      (fun ω => expReverseLogPath (strictLogPath ω))).map glFiniteEnhancedPath
  have hz : (positiveLogChamberHomeomorph n).symm (expReverseRow z) = z :=
    (positiveLogChamberHomeomorph n).symm_apply_apply z
  have hExp : Measurable (fun ω : StrictLogPathSpace n => expReverseLogPath (strictLogPath ω)) :=
    (measurable_expReverseLogPath n).comp strictLogPath_measurable
  rw [hz, Measure.map_map continuous_glFiniteEnhancedPath.measurable hExp]
  rfl

/-- Every observed finite rank of the embedded strict finite GL law
remains positive at all times. -/
theorem glFiniteEnhancedLaw_pos_ae {n : ℕ} (θ : ℝ) (x : StrictWPlus n) :
    ∀ᵐ p ∂(glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val) : Measure (Path UpsilonPlus)),
      ∀ (t : Time) (i : ℕ), i < n → 0 < (p t).val.1 i := by
  let z := (positiveLogChamberHomeomorph n).symm x
  have hx : expReverseRow z = x := (positiveLogChamberHomeomorph n).apply_symm_apply x
  rw [← hx, ← glFiniteEnhancedOfStrictLog_law θ z,
    measurableEmbedding_glFiniteEnhancedOfStrictLog.ae_map_iff]
  exact ae_of_all _ glFiniteEnhancedOfStrictLog_coord_pos

private def finiteGibbsExteriorIndex {n l k : ℕ} (hn : l+k ≤ n) {a b : Time}
    (q : GLGibbsExteriorIndex l k a b) (hi : q.val.1 < n) :
    InteriorBridgeExterior (interiorBridgeBlock n (n-(l+k)) k) a b :=
  ⟨((⟨q.val.1, hi⟩ : Fin n).rev, q.val.2), fun ⟨h, hl, hr⟩ =>
    let hm := (rev_mem_interiorBridgeBlock_iff hn ⟨q.val.1, hi⟩).mp h
    q.property ⟨hm.1, hm.2, hl, hr⟩⟩

private def liftFiniteGibbsExterior {n l k : ℕ} (hn : l+k ≤ n) {a b : Time}
    (e : InteriorBridgeExterior (interiorBridgeBlock n (n-(l+k)) k) a b → ℝ)
    (q : GLGibbsExteriorIndex l k a b) : ℝ :=
  if hi : q.val.1 < n then Real.exp (e (finiteGibbsExteriorIndex hn q hi)) / (n : ℝ) else 0

private theorem measurable_liftFiniteGibbsExterior {n l k : ℕ} (hn : l+k ≤ n)
    (a b : Time) :
    Measurable (liftFiniteGibbsExterior (a := a) (b := b) hn) := by
  apply Measurable.of_eval
  intro q
  by_cases h : q.val.1 < n
  · simp only [liftFiniteGibbsExterior, dite_eq_left h]
    exact (Real.continuous_exp.measurable.comp (measurable_pi_apply
      (finiteGibbsExteriorIndex hn q h))).div_const _
  · simp only [liftFiniteGibbsExterior, dite_eq_right h]
    exact measurable_const

private theorem liftFiniteGibbsExterior_eq {n l k : ℕ} (hn : l+k ≤ n)
    (a b : Time) (ω : StrictLogPathSpace n) :
    liftFiniteGibbsExterior hn (globalInteriorLogExterior
      (interiorBridgeBlock n (n-(l+k)) k) a b ω.val) =
      glGibbsExteriorCoordinates l k a b (glFiniteEnhancedOfStrictLog ω) := by
  funext q
  unfold liftFiniteGibbsExterior glGibbsExteriorCoordinates
  rw [glFiniteEnhancedOfStrictLog_coord]
  by_cases h : q.val.1 < n
  · simp only [dite_eq_left h]
    rfl
  · simp only [dite_eq_right h]

/-- Any measurable test of the literal receiving exterior lifts
to a measurable test of the finite logarithmic exterior. Tail ranks
beyond the finite row are deterministic zeros. -/
theorem glGibbsExteriorTest_lift {n l k : ℕ} (hn : l+k ≤ n) (a b : Time)
    (G : Path UpsilonPlus → ℝ) (hG : Measurable[external l k a b] G) :
    ∃ H : LogRowPath n → ℝ,
      Measurable[MeasurableSpace.comap (globalInteriorLogExterior
        (interiorBridgeBlock n (n-(l+k)) k) a b) inferInstance] H ∧
      ∀ ω : StrictLogPathSpace n, H ω.val = G (glFiniteEnhancedOfStrictLog ω) := by
  rw [external_eq_comap_glGibbsExteriorCoordinates] at hG
  obtain ⟨F, hFm, he⟩ := hG.exists_eq_measurable_comp
  let J := F ∘ liftFiniteGibbsExterior (a := a) (b := b) hn
  let S := interiorBridgeBlock n (n-(l+k)) k
  refine ⟨J ∘ globalInteriorLogExterior S a b,
    (hFm.comp (measurable_liftFiniteGibbsExterior hn a b)).comp (comap_measurable _), ?_⟩
  intro ω
  change F (liftFiniteGibbsExterior hn (globalInteriorLogExterior S a b ω.val)) = _
  rw [liftFiniteGibbsExterior_eq, he]
  rfl

end GLNSpde
