module

public import GLNSpde.Boundary.PositiveGLFixedTimeUniform
public import GLNSpde.Finite.CompactContainment
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tightness of the actual finite GL marginals in the enhanced positive
boundary. This uses the checked finite trace maximal estimate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace GLNSpde
open Draft

/-- The actual finite GL time marginal, with the paper's single rank
normalization and enhanced trace. -/
def glPositiveFiniteEnhancedTimeLaw (θ : ℝ) (t : Time) {n : ℕ} (x : WPlus n) :
    ProbabilityMeasure UpsilonPlus :=
  (closedGLFiniteLaw θ x).map (fun p => glFiniteEnhancedRow (p t))

/-- The finite trace maximal estimate gives tightness in the actual enhanced
boundary for every enhanced-converging deterministic initial array. -/
theorem glPositiveFiniteEnhancedTimeLaw_tight (θ : ℝ) (t : Time)
    (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    IsTightMeasureSet (range (fun n => (glPositiveFiniteEnhancedTimeLaw θ t (a n) : Measure UpsilonPlus))) := by
  have hg : Tendsto (fun n => (glFiniteEnhancedRow (a n)).val.2) atTop (𝓝 v.val.2) :=
    (continuous_snd.tendsto v.val).comp ha
  obtain ⟨r, hr⟩ := hg.isCompact_insert_range.bddAbove
  let C := max 0 r
  have hC (n : ℕ) : (glFiniteEnhancedRow (a n)).val.2 ≤ C :=
    (hr (mem_insert_of_mem _ (mem_range_self n))).trans (le_max_right _ _)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let b := (C+1)/ε.toReal
  have hb : 0 < b := div_pos (by dsimp [C]; positivity) he
  obtain ⟨K, hK, hBound⟩ := finiteGL_compactContainment θ t hb
  refine ⟨K, hK, ?_⟩
  rintro ρ ⟨n, rfl⟩
  let P : Measure (Path (WPlus (n+1))) := closedGLFiniteLaw θ (a n)
  let E : Set (Path (WPlus (n+1))) := {p | ∃ s ≤ t, glFiniteEnhancedRow (p s) ∉ K}
  have hi := hBound (n+1) (closedGLFiniteLaw θ (a n)) (a n)
    (closedGLFiniteLaw_start θ (a n)) (closedGLFiniteLaw_solvesSDE θ (a n))
  change b * P.real E ≤ (glFiniteEnhancedRow (a n)).val.2 at hi
  have hmap : Measurable (fun p : Path (WPlus (n+1)) => glFiniteEnhancedRow (p t)) :=
    continuous_glFiniteEnhancedRow.measurable.comp (ContinuousMap.measurable_eval t)
  have hm : (glPositiveFiniteEnhancedTimeLaw θ t (a n) : Measure UpsilonPlus).real Kᶜ ≤ P.real E := by
    change (P.map (fun p => glFiniteEnhancedRow (p t))).real Kᶜ ≤ P.real E
    rw [measureReal_def, Measure.map_apply hmap hK.measurableSet.compl]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp => ⟨t, le_rfl, hp⟩))
  have hreal : (glPositiveFiniteEnhancedTimeLaw θ t (a n) : Measure UpsilonPlus).real Kᶜ ≤ ε.toReal := by
    apply le_of_mul_le_mul_left ?_ hb
    have hmul : b * ε.toReal = C+1 := div_mul_cancel₀ _ he.ne'
    rw [hmul]
    exact ((mul_le_mul_of_nonneg_left hm hb.le).trans hi).trans ((hC n).trans (by linarith))
  have hh := ENNReal.ofReal_le_ofReal hreal
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal htop] using hh

end GLNSpde
