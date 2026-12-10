import GLNSpde.Entire.GLPositiveTimeMassFiniteBound
import GLNSpde.Boundary.PositiveGLISDEPathLimit

/-! The positive-time exact-mass input to Proposition 2.20 of
arXiv:2605.06429v1. Rank-uniform bounds pass to the enhanced path
law along strictly positive finite approximants of every initial state. -/

noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace GLNSpde
open Draft

/-- The open crossing estimate passes through Proposition 2.4, with
the same quantitative bound on every compact time interval. -/
theorem glBoundarySmoothedMassResidual_crossing_le (θ : ℝ) (v : UpsilonPlus)
    {ε : ℝ} (hε : 0 < ε) (T : Time) {δ : ℝ} (hδ : 0 < δ)
    {R : ℝ} (hR : v.val.2 + 1 < R) :
    (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure.real
      {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖} ≤
      8 * ε * R * (T : ℝ) / δ ^ 2 + (v.val.2 + 1) *
        Real.exp (|θ / 2| * (T : ℝ)) / R := by
  obtain ⟨a, ha⟩ := exists_strictGLApproximation v
  obtain ⟨μ, hgraph, hμ⟩ := (glBoundaryPathFamily_spec θ).2 v (fun n => (a n).val) ha
  let ν (n : ℕ) := positiveISDEPathLaw (glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n).val))
  let V := positiveISDEPathLaw (glBoundaryPathFamily θ v)
  let G : Set (ISDE.Path ISDE.OmegaPlus) := {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖}
  let b := v.val.2 + 1
  let C := Real.exp (|θ / 2| * (T : ℝ))
  let c := 8 * ε * R * (T : ℝ) / δ ^ 2 + b * C / R
  have hv : 0 ≤ v.val.2 :=
    (tsum_nonneg v.property.1.2).trans v.property.2.2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hRp : 0 < R := hb.trans_lt hR
  have hW : Tendsto ν atTop (𝓝 V) := by
    have hc := positiveISDEPathLawHomeomorph.continuous.tendsto (glBoundaryPathFamily θ v)
    exact (hc.comp hμ).congr fun n => congrArg positiveISDEPathLaw
      ((glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n))
  have hi : Tendsto (fun n => ∑ i, scaledRow (a n).val.val i) atTop (𝓝 v.val.2) :=
    (continuous_snd.tendsto v.val).comp ha
  have hInit : ∀ᶠ n in atTop, (∑ i, scaledRow (a n).val.val i) ≤ b := by
    exact (hi.eventually (Iio_mem_nhds (lt_add_one v.val.2))).mono fun _ h => h.le
  have hBound : ∀ᶠ n in atTop, (ν n).toMeasure.real G ≤ c := by
    filter_upwards [hInit] with n hn
    have h := glFiniteSmoothedMassResidual_crossing_le θ (Nat.succ_pos n) (a n)
      hε T hRp (hn.trans hR.le) hδ
    apply h.trans
    apply add_le_add
    · have hprod : 0 ≤ ε * R * (T : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by linarith only [hprod]) (sq_nonneg δ)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)) hRp.le
  have hBound' : ∀ᶠ n in atTop, (ν n).toMeasure G ≤ ENNReal.ofReal c := by
    filter_upwards [hBound] with n hn
    have h := ENNReal.ofReal_le_ofReal hn
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hW
    (isOpen_glSmoothedMassResidual_crossing θ hε T δ)
  have hTop : V.toMeasure G ≤ ENNReal.ofReal c := by
    apply hLim.trans
    refine Filter.liminf_le_of_le (hf := ⟨⊥, Eventually.of_forall fun _ => bot_le⟩) ?_
    intro l hl
    obtain ⟨n, hnl, hnc⟩ := (hl.and hBound').exists
    exact hnl.trans hnc
  have hc : 0 ≤ c := by dsimp [c, C]; positivity
  change V.toMeasure.real G ≤ c
  simpa only [Measure.real, ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hTop

/-- All positive times have exact mass on one full-measure event under
the actual GL enhanced path law, transported to the pinned ISDE space. -/
theorem glBoundaryPathLaw_ae_exactMass_positive (θ : ℝ) (v : UpsilonPlus) :
    ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      ∀ t > 0, ISDE.MassIsExact (p t) := by
  have hb : 0 ≤ v.val.2 + 1 :=
    add_nonneg ((tsum_nonneg v.property.1.2).trans v.property.2.2) zero_le_one
  exact ae_exactMass_positive_of_glSmoothedMassResidual_bound θ _ hb
    (fun T => (v.val.2 + 1) * Real.exp (|θ / 2| * (T : ℝ)))
    (fun _ hε T _ hδ _ hR => glBoundarySmoothedMassResidual_crossing_le θ v hε T hδ hR)

/-- The receiving enhanced trace therefore equals the sum of its
particle coordinates simultaneously for every strictly positive time. -/
theorem glBoundaryPathFamily_ae_sum_particles_eq_trace (θ : ℝ) (v : UpsilonPlus) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      ∀ t > 0, (∑' i, (p t).val.1 i) = (p t).val.2 := by
  have h := glBoundaryPathLaw_ae_exactMass_positive θ v
  change ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)).map positiveISDEPathHomeomorph,
    ∀ t > 0, ISDE.MassIsExact (p t) at h
  exact (ae_of_ae_map positiveISDEPathHomeomorph.measurable.aemeasurable h).mono fun _ hp t ht =>
    hp t ht

end GLNSpde
