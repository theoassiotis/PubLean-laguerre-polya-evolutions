import GLNSpde.Boundary.PositiveGLISDEPathLimit

/-! The pathwise long-time conclusion in the proof of Theorem 1.4. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace GLNSpde
open Draft

/-- The same deterministic integrating factor on the enhanced path. -/
def glBoundaryDiscountedTrace (θ : ℝ) (p : Path UpsilonPlus) (t : Time) : ℝ :=
  Real.exp (-(θ / 2) * (t : ℝ)) * (p t).val.2

private theorem isOpen_glBoundaryDiscountedTrace_crossing (θ : ℝ) (T : Time) (R : ℝ) :
    IsOpen {p : Path UpsilonPlus | ∃ t ≤ T, R < glBoundaryDiscountedTrace θ p t} := by
  have he : {p : Path UpsilonPlus | ∃ t ≤ T, R < glBoundaryDiscountedTrace θ p t} =
      ⋃ t : Iic T, {p : Path UpsilonPlus | R < glBoundaryDiscountedTrace θ p t.val} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_Iic]
    constructor <;> rintro ⟨t, ht, hp⟩ <;> exact ⟨t, ht, hp⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    (((continuous_snd.comp continuous_subtype_val).comp (continuous_eval_const t.val)).const_mul _)

private theorem glBoundaryDiscountedTrace_finite {n : ℕ} (θ : ℝ)
    (p : Path (WPlus n)) (t : Time) :
    glBoundaryDiscountedTrace θ (glFiniteEnhancedPath p) t = glDiscountedTrace θ p t := rfl

/-- The finite nonnegative discounted trace maximal bound passes to the
actual boundary law, uniformly over every finite horizon. -/
theorem glBoundaryDiscountedTrace_crossing_le (θ : ℝ) (v : UpsilonPlus)
    (T : Time) {R : ℝ} (hR : 0 < R) :
    (glBoundaryPathFamily θ v).toMeasure {p | ∃ t ≤ T, R < glBoundaryDiscountedTrace θ p t} ≤
      ENNReal.ofReal (v.val.2 / R) := by
  let a := positiveApproximation v
  obtain ⟨ν, hg, hw⟩ := (glBoundaryPathFamily_spec θ).2 v a (tendsto_positiveApproximation v)
  let A : Set (Path UpsilonPlus) := {p | ∃ t ≤ T, R < glBoundaryDiscountedTrace θ p t}
  have hA := isOpen_glBoundaryDiscountedTrace_crossing θ T R
  have hB (n : ℕ) : (ν n).toMeasure A ≤ ENNReal.ofReal (v.val.2 / R) := by
    rw [(glFiniteEnhancedLaw_graph_iff _ _).mp (hg n)]
    change ((closedGLFiniteLaw θ (a n)).toMeasure.map glFiniteEnhancedPath) A ≤ _
    rw [Measure.map_apply continuous_glFiniteEnhancedPath.measurable hA.measurableSet]
    let P := (closedGLFiniteLaw θ (a n)).toMeasure
    let H := {p : Path (WPlus (n+1)) | R ≤ prefixNorm T (glDiscountedTrace θ p)}
    have hF := finiteGL_discountedTrace_maximal θ (closedGLFiniteLaw θ (a n)) (a n)
      (closedGLFiniteLaw_start θ (a n)) (closedGLFiniteLaw_solvesSDE θ (a n)) T hR
    have hSub : glFiniteEnhancedPath ⁻¹' A ⊆ H := by
      rintro p ⟨t, ht, hp⟩
      rw [glBoundaryDiscountedTrace_finite] at hp
      change R ≤ prefixNorm T (glDiscountedTrace θ p)
      by_contra! hbad
      exact (not_lt_of_ge ((hp.trans_le (Real.le_norm_self _)).le))
        ((prefixNorm_lt_iff.mp hbad) t ht)
    have he : P.real H ≤ v.val.2 / R := by
      rw [← sum_scaled_positiveApproximation v n]
      exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hF)
    have hc := ENNReal.ofReal_le_ofReal he
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hc
    exact (measure_mono hSub).trans hc
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hA).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hB).frequently)

/-- On one full-measure event the discounted enhanced trace is bounded
over the entire half-line. -/
theorem glBoundaryDiscountedTrace_ae_bounded (θ : ℝ) (v : UpsilonPlus) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v).toMeasure,
      ∃ R : ℝ, ∀ t : Time, glBoundaryDiscountedTrace θ p t ≤ R := by
  let P := (glBoundaryPathFamily θ v).toMeasure
  let A (R : ℝ) (T : Time) : Set (Path UpsilonPlus) :=
    {p | ∃ t ≤ T, R < glBoundaryDiscountedTrace θ p t}
  have hAll (R : ℝ) (hR : 0 < R) :
      P {p | ∃ t : Time, R < glBoundaryDiscountedTrace θ p t} ≤ ENNReal.ofReal (v.val.2 / R) := by
    have he : {p | ∃ t : Time, R < glBoundaryDiscountedTrace θ p t} =
        ⋃ n : ℕ, A R n := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, A]
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact ⟨n, t, hn, ht⟩
      · rintro ⟨n, t, _, ht⟩
        exact ⟨t, ht⟩
    have hMon : Monotone (fun n : ℕ => A R n) := by
      intro n m hnm p
      rintro ⟨t, ht, hp⟩
      exact ⟨t, ht.trans (Nat.cast_le.mpr hnm), hp⟩
    rw [he, hMon.measure_iUnion]
    exact iSup_le fun n => glBoundaryDiscountedTrace_crossing_le θ v n hR
  rw [ae_iff]
  let B := {p : Path UpsilonPlus | ¬∃ R : ℝ, ∀ t : Time, glBoundaryDiscountedTrace θ p t ≤ R}
  have hBound (R : ℝ) (hR : 0 < R) : P B ≤ ENNReal.ofReal (v.val.2 / R) := by
    refine (measure_mono ?_).trans (hAll R hR)
    intro p hp
    have hp' : ¬∀ t : Time, glBoundaryDiscountedTrace θ p t ≤ R := fun h => hp ⟨R, h⟩
    push Not at hp'
    exact hp'
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (v.val.2 / R)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def, id_eq] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
        (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop))
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    ((eventually_gt_atTop 0).mono fun R hR => hBound R hR)) bot_le

/-- At negative drift, the positive enhanced trace tends to zero
almost surely as real time tends to infinity. -/
theorem glBoundaryTrace_ae_tendsto_zero (θ : ℝ) (hθ : θ < 0) (v : UpsilonPlus) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v).toMeasure,
      Tendsto (fun t : Time => (p t).val.2) atTop (𝓝 0) := by
  filter_upwards [glBoundaryDiscountedTrace_ae_bounded θ v] with p hp
  obtain ⟨R, hR⟩ := hp
  have hnon (t : Time) : 0 ≤ (p t).val.2 :=
    (tsum_nonneg (p t).property.1.2).trans (p t).property.2.2
  have hle (t : Time) : (p t).val.2 ≤ R * Real.exp ((θ / 2) * (t : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (hR t) (Real.exp_nonneg ((θ / 2) * (t : ℝ)))
    unfold glBoundaryDiscountedTrace at h
    rwa [mul_right_comm, ← Real.exp_add, ← add_mul, neg_add_cancel, zero_mul, Real.exp_zero,
      one_mul] at h
  have he : Tendsto (fun t : Time => Real.exp ((θ / 2) * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (div_neg_of_neg_of_pos hθ (by norm_num : (0 : ℝ) < 2))).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  apply squeeze_zero hnon hle
  simpa only [mul_zero] using he.const_mul R

private theorem positivePath_tendsto_zero_of_trace (p : Path UpsilonPlus)
    (h : Tendsto (fun t : Time => (p t).val.2) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 positiveZeroState) := by
  apply tendsto_subtype_rng.mpr
  apply Filter.Tendsto.prodMk_nhds _ h
  apply tendsto_pi_nhds.mpr
  intro i
  apply squeeze_zero (fun t => (p t).property.1.2 i) (fun t => positiveState_coordinate_le (p t) i)
  simpa only [zero_div] using h.div_const ((i : ℝ) + 1)

theorem positiveCanonicalHomeomorph_zeroState_apply (z : ℂ) :
    (positiveCanonicalHomeomorph positiveZeroState).val.val z = 1 := by
  rw [positiveCanonicalHomeomorph_apply]
  simp [positiveProduct, positiveZeroState]

/-- For every enhanced initial state and θ<0, the actual entire path
converges almost surely to the constant one in the compact-open topology. -/
theorem glBoundaryEntirePath_ae_tendsto_constantOne (θ : ℝ) (hθ : θ < 0) (v : UpsilonPlus) :
    ∀ᵐ p : Path LPPlus ∂(positiveCanonicalPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      Tendsto p atTop (𝓝 (positiveCanonicalHomeomorph positiveZeroState)) := by
  change ∀ᵐ p ∂(glBoundaryPathFamily θ v).toMeasure.map positiveCanonicalPathHomeomorph, _
  rw [positiveCanonicalPathHomeomorph.measurableEmbedding.ae_map_iff]
  exact (glBoundaryTrace_ae_tendsto_zero θ hθ v).mono fun p hp =>
    (positiveCanonicalHomeomorph.continuous.tendsto positiveZeroState).comp
      (positivePath_tendsto_zero_of_trace p hp)


/-- Equivalently, on a single full-measure event the entire functions
converge uniformly on every compact subset of the complex plane. -/
theorem glBoundaryEntirePath_ae_tendstoUniformlyOn_constantOne (θ : ℝ) (hθ : θ < 0)
    (v : UpsilonPlus) :
    ∀ᵐ p : Path LPPlus ∂(positiveCanonicalPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun t : Time => ((p t).val.val : ℂ → ℂ))
          (fun _ : ℂ => 1) atTop K := by
  filter_upwards [glBoundaryEntirePath_ae_tendsto_constantOne θ hθ v] with p hp K hK
  have hc : Tendsto (fun t : Time => (p t).val.val) atTop
      (𝓝 (positiveCanonicalHomeomorph positiveZeroState).val.val) :=
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto _).comp hp
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc) K hK
  have hOne : ((positiveCanonicalHomeomorph positiveZeroState).val.val : ℂ → ℂ) =
      (fun _ : ℂ => 1) := funext positiveCanonicalHomeomorph_zeroState_apply
  rwa [hOne] at hu

end GLNSpde
