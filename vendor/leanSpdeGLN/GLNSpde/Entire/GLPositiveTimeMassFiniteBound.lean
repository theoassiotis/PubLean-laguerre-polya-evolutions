import GLNSpde.Entire.GLPositiveTimeMassBalance
import GLNSpde.Finite.GLMassIto
import GLNSpde.Finite.ClosedGLStrictSupport
import ISDE.Characteristic.StoppedDiagonalItoMaximal
import LaguerreEvolution.Internal.LaguerreTraceMomentLimit

/-! The rank-uniform martingale maximal bound for the actual finite
GL laws at strict positive starts. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft ISDE.Finite

private theorem glSmoothedMass_defect_enhanced {N : ℕ} (ε : ℝ) (x : WPlus N) :
    ISDE.smoothedMassDefect ε (positiveISDEOmega (glFiniteEnhancedRow x)) =
      finiteSmoothedMass ε (scaledRow x.val) := by
  rw [positiveISDEOmega_glFiniteEnhancedRow]
  exact ISDE.smoothedMassDefect_embedScaled ε (ISDE.scaleFiniteRow x)

private theorem glSmoothedMass_tail_enhanced {N : ℕ} {ε : ℝ} (hε : 0 < ε) (x : WPlus N) :
    ISDE.smoothedTraceTail ε (positiveISDEOmega (glFiniteEnhancedRow x)) =
      finiteSmoothedMassTail ε (scaledRow x.val) := by
  rw [positiveISDEOmega_glFiniteEnhancedRow]
  exact ISDE.smoothedTraceTail_embedScaled hε (ISDE.scaleFiniteRow x)

private theorem isOpen_glFinite_traceCrossing {N : ℕ} (T : Time) (R : ℝ) :
    IsOpen {p : Path (WPlus N) | ∃ t ≤ T, R < ∑ i, scaledRow (p t).val i} := by
  have he : {p : Path (WPlus N) | ∃ t ≤ T, R < ∑ i, scaledRow (p t).val i} =
      ⋃ t : Iic T, {p : Path (WPlus N) | R < ∑ i, scaledRow (p t.val).val i} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.mem_Iic]
    constructor <;> rintro ⟨t, ht, hp⟩ <;> exact ⟨t, ht, hp⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_eval_const t.val))).div_const _)

private theorem closedGLFiniteLaw_traceCrossing_le (θ : ℝ) {N : ℕ} (x : WPlus N)
    (T : Time) {R : ℝ} (hR : 0 < R) :
    (closedGLFiniteLaw θ x : Measure (Path (WPlus N))).real
      {p | ∃ t ≤ T, R < ∑ i, scaledRow (p t).val i} ≤
      (∑ i, scaledRow x.val i) * Real.exp (|θ / 2| * (T : ℝ)) / R := by
  let C := Real.exp (|θ / 2| * (T : ℝ))
  have hC : 0 < C := Real.exp_pos _
  let a := R / C
  have ha : 0 < a := div_pos hR hC
  have h := finiteGL_discountedTrace_maximal θ _ x (closedGLFiniteLaw_start θ x)
    (closedGLFiniteLaw_solvesSDE θ x) T ha
  have hsub : {p : Path (WPlus N) | ∃ t ≤ T, R < ∑ i, scaledRow (p t).val i} ⊆
      {p | a ≤ prefixNorm T (glDiscountedTrace θ p)} := by
    rintro p ⟨t, ht, hp⟩
    have hfactor : (∑ i, scaledRow (p t).val i) = Real.exp ((θ / 2) * (t : ℝ)) *
        glDiscountedTrace θ p t := by
      change _ = Real.exp ((θ / 2) * (t : ℝ)) * (Real.exp (-(θ / 2) * (t : ℝ)) * _)
      rw [← mul_assoc, ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, one_mul]
    have hexp : Real.exp ((θ / 2) * (t : ℝ)) ≤ C := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) t.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg _))
    rw [hfactor] at hp
    have hsmall : a < glDiscountedTrace θ p t := (div_lt_iff₀ hC).mpr
      ((hp.trans_le (mul_le_mul_of_nonneg_right hexp (glDiscountedTrace_nonneg θ p t))).trans_eq
        (mul_comm _ _))
    change a ≤ prefixNorm T (glDiscountedTrace θ p)
    by_contra! hbad
    exact (not_lt_of_ge ((hsmall.trans_le (Real.le_norm_self _)).le)) ((prefixNorm_lt_iff.mp hbad) t ht)
  have hmeasure := measureReal_mono (μ := (closedGLFiniteLaw θ x : Measure (Path (WPlus N))))
    hsub (measure_ne_top _ _)
  calc
    _ ≤ (∑ i, scaledRow x.val i) / a :=
      (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hmeasure ha.le).trans h)
    _ = _ := by simp only [a, C, div_div_eq_mul_div]

set_option maxHeartbeats 1000000 in
/-- For finite GL the stopped stochastic part is small uniformly in
rank. There is no rank-dependent residual error once immigration is
removed. The trace-crossing term is the checked discounted-trace bound. -/
theorem glFiniteSmoothedMassResidual_crossing_le (θ : ℝ) {N : ℕ} (hN : 0 < N)
    (x : StrictWPlus N) {ε : ℝ} (hε : 0 < ε) (T : Time)
    {R : ℝ} (hR : 0 < R) (hStart : (∑ i, scaledRow x.val.val i) ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    (positiveISDEPathLaw (glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val)) :
      Measure (ISDE.Path ISDE.OmegaPlus)).real
      {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖} ≤
      2 * ε * R * (T : ℝ) / δ ^ 2 +
        (∑ i, scaledRow x.val.val i) * Real.exp (|θ / 2| * (T : ℝ)) / R := by
  let μ := closedGLFiniteLaw θ x.val
  obtain ⟨Ω, m, P, F, Y, B, hY, hμ, hYa, _, hB, hInt, hSDE⟩ :=
    closedGLFiniteLaw_solvesSDE θ x.val
  let : MeasurableSpace Ω := m
  let Q : Measure Ω := P
  let D := riderValkoSourceBasis hB
  let V : Path (WPlus N) → ISDE.Path ISDE.OmegaPlus :=
    positiveISDEPathHomeomorph ∘ glFiniteEnhancedPath
  have hV : Measurable (V : Path (WPlus N) → ISDE.Path ISDE.OmegaPlus) :=
    positiveISDEPathHomeomorph.measurable.comp continuous_glFiniteEnhancedPath.measurable
  let L := V ∘ Y
  have hL : Measurable L := hV.comp hY
  have hmap : Q.map L =
      (positiveISDEPathLaw (glFiniteEnhancedLaw μ) : Measure (ISDE.Path ISDE.OmegaPlus)) := by
    rw [← Measure.map_map hV hY, hμ]
    change (μ : Measure (Path (WPlus N))).map V =
      ((μ : Measure (Path (WPlus N))).map glFiniteEnhancedPath).map positiveISDEPathHomeomorph
    exact (Measure.map_map positiveISDEPathHomeomorph.measurable
      continuous_glFiniteEnhancedPath.measurable).symm
  let G (t : Time) (w : Ω) : ℝ := ∑ i, scaledRow (Y w t).val i
  let q (t : Time) (w : Ω) := 2 * R - G t w
  let τ := boundedClosedExitTime q T
  let K := glSmoothedMassNoise Y ε
  let M := glSmoothedMassMartingale Y hB hYa hε
  have hqa : StronglyAdapted D.filtration q := by
    intro t
    refine stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_)
    exact (continuous_apply i).comp_stronglyMeasurable (stronglyAdapted_scaledRow Y hYa t)
  have hqc : ∀ᵐ w ∂Q, Continuous (fun t => q t w) := ae_of_all _ fun w =>
    continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_scaledRow_path Y w))
  have hY0 : ∀ᵐ w ∂Q, Y w 0 = x.val := by
    have hset : MeasurableSet {p : Path (WPlus N) | p 0 = x.val} :=
      measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const
    have h := closedGLFiniteLaw_start θ x.val
    change ∀ᵐ p ∂(μ : Measure (Path (WPlus N))), p 0 = x.val at h
    rw [← hμ] at h
    exact (ae_map_iff hY.aemeasurable hset).mp h
  have hStrict : ∀ᵐ w ∂Q, ∀ t : Time, StrictAnti (Y w t).val := by
    have h := closedGLFiniteLaw_strict_positive_everywhere θ x
    change ∀ᵐ p ∂(μ : Measure (Path (WPlus N))), ∀ t : Time,
      StrictAnti (p t).val ∧ ∀ i, 0 < (p t).val i at h
    rw [← hμ] at h
    exact ((ae_map_iff hY.aemeasurable (measurableSet_glStrictFinitePaths N)).mp h).mono
      (fun _ hw t => (hw t).1)
  have hcap : ∀ᵐ w ∂Q, ∀ r ≤ τ w, G r w ≤ 2 * R := by
    filter_upwards [hqc, hY0] with w hc h0 r hr
    have hq0 : 0 ≤ q 0 w := by
      change 0 ≤ 2 * R - ∑ i, scaledRow (Y w 0).val i
      rw [h0]
      linarith only [hStart, hR]
    exact sub_nonneg.mp (boundedClosedExitTime_nonneg_through q T w hc hq0 r hr)
  have hKbound : ∀ᵐ w ∂Q, ∀ r ≤ τ w, ∀ i, ‖K i r w‖ ≤ (⟨ε, hε.le⟩ : ℝ≥0) := by
    apply ae_of_all
    intro w r _ i
    change ‖finiteSmoothedMassCoefficient ε (scaledRow (Y w r).val) i‖ ≤ ε
    rw [Real.norm_of_nonneg (finiteSmoothedMassCoefficient_nonneg hε (scaledRow_nonneg (Y w r)) i)]
    exact finiteSmoothedMassCoefficient_le hε (scaledRow_nonneg (Y w r)) i
  have hKenergy : ∀ᵐ w ∂Q, ∀ r ≤ τ w, (∑ i, K i r w ^ 2) ≤ 2 * ε * R := by
    filter_upwards [hcap] with w hc r hr
    calc
      _ ≤ ε * G r w := sum_sq_finiteSmoothedMassCoefficient_le hε (scaledRow_nonneg (Y w r))
      _ ≤ 2 * ε * R := by nlinarith only [mul_le_mul_of_nonneg_left (hc r hr) hε.le]
  let A : Set (ISDE.Path ISDE.OmegaPlus) := {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖}
  let H : Set (Path (WPlus N)) := {p | ∃ t ≤ T, R < ∑ i, scaledRow (p t).val i}
  let E := {w : Ω | ∃ t ≤ T, δ < ‖M (min t (τ w)) w‖}
  have hE : Q.real E ≤ (T : ℝ) * (2 * ε * R) / δ ^ 2 :=
    diagonalCoordinateIto_stopped_maximal_probability_le D K (glSmoothedMassNoise_adapted Y hYa hε)
      (glSmoothedMassNoise_continuous Y hε) q hqa hqc T ⟨ε,hε.le⟩ _ (by positivity)
      hKbound hKenergy hδ
  have hH : Q.real (Y ⁻¹' H) ≤ (∑ i, scaledRow x.val.val i) *
      Real.exp (|θ / 2| * (T : ℝ)) / R := by
    rw [Measure.real, ← Measure.map_apply hY ((isOpen_glFinite_traceCrossing T R).measurableSet),
      hμ]
    exact closedGLFiniteLaw_traceCrossing_le θ x.val T hR
  have hResidual : ∀ᵐ w ∂Q, ∀ t, glSmoothedMassResidual θ ε t (L w) = M t w := by
    have hEq := ae_glFiniteSmoothedMass_equation θ hN Y hB hYa hSDE
      (hInt.mono fun _ hw i t => hw i (t : ℝ)) hStrict hε
    filter_upwards [hEq] with w hw t
    let a (r : ℝ) := ISDE.smoothedTraceTail ε (L w r.toNNReal)
    have ha : Continuous a :=
      (ISDE.continuous_smoothedTraceTail hε).comp ((L w).continuous.comp continuous_real_toNNReal)
    have hTail (s : Time) : ISDE.smoothedTraceTail ε (L w s) =
        finiteSmoothedMassTail ε (scaledRow (Y w s).val) := glSmoothedMass_tail_enhanced hε (Y w s)
    have hDefect (s : Time) : ISDE.smoothedMassDefect ε (L w s) =
        finiteSmoothedMass ε (scaledRow (Y w s).val) := glSmoothedMass_defect_enhanced ε (Y w s)
    have hEqT := hw t
    rw [← hDefect t, ← hDefect 0, ← intervalIntegral.integral_of_le t.coe_nonneg] at hEqT
    simp_rw [← hTail] at hEqT
    change _ = _ + M t w + (∫ r in (0 : ℝ)..(t : ℝ), glFiniteSmoothedMassDrift θ ε (a r))
      at hEqT
    have hI : (∫ r in (0 : ℝ)..(t : ℝ), glFiniteSmoothedMassDrift θ ε (a r)) =
        (θ / 2) * (∫ r in (0 : ℝ)..(t : ℝ), a r) -
          (∫ r in (0 : ℝ)..(t : ℝ), a r ^ 2) / (2 * ε) := by
      simp only [glFiniteSmoothedMassDrift]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div]
      · exact (ha.const_mul _).intervalIntegrable _ _
      · exact ((ha.pow 2).div_const _).intervalIntegrable _ _
    rw [hI] at hEqT
    rw [glSmoothedMassResidual_eq]
    change ISDE.smoothedMassDefect ε (L w t) - ISDE.smoothedMassDefect ε (L w 0) -
      (θ / 2) * (∫ r in (0 : ℝ)..(t : ℝ), a r) +
        (∫ r in (0 : ℝ)..(t : ℝ), a r ^ 2) / (2 * ε) = _
    linarith only [hEqT]
  have hIn : ∀ᵐ w ∂Q, w ∈ L ⁻¹' A → w ∈ E ∪ Y ⁻¹' H := by
    filter_upwards [hResidual, hqc] with w hMw hqw
    rintro ⟨t, ht, hδt⟩
    by_cases hw : Y w ∈ H
    · exact Or.inr hw
    · have hP (s : Time) (hs : s ≤ T) : G s w ≤ R :=
        le_of_not_gt (fun h => hw ⟨s, hs, h⟩)
      have hτ : τ w = T := boundedClosedExitTime_eq_cap_of_positive q T w hqw fun s hs => by
        change 0 < 2 * R - G s w
        linarith only [hP s hs, hR]
      refine Or.inl ⟨t, ht, ?_⟩
      rw [hτ, min_eq_left ht, ← hMw t]
      exact hδt
  have hMeasure : Q.real (L ⁻¹' A) ≤ Q.real (E ∪ Y ⁻¹' H) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hIn)
  change (positiveISDEPathLaw (glFiniteEnhancedLaw μ) : Measure (ISDE.Path ISDE.OmegaPlus)).real A ≤ _
  rw [← hmap, Measure.real,
    Measure.map_apply hL (isOpen_glSmoothedMassResidual_crossing θ hε T δ).measurableSet]
  have hFirst : (T : ℝ) * (2 * ε * R) / δ ^ 2 = 2 * ε * R * (T : ℝ) / δ ^ 2 := by ring
  exact hMeasure.trans ((measureReal_union_le _ _).trans (add_le_add (hE.trans_eq hFirst) hH))

end GLNSpde
