import ISDE.Characteristic.FiniteSmoothedMassIto
import ISDE.Characteristic.SmoothedMassResidual
import ISDE.Characteristic.StoppedDiagonalItoMaximal
import ISDE.Finite.MatrixTraceContainment
import ISDE.Theorem1_3Reduction
import LaguerreEvolution.Internal.LaguerreTraceMomentLimit

/-! Uniform estimates for the smoothed mass residual of the actual
scaled closed-chamber finite paths. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology

namespace ISDE

open ISDE.Finite LaguerreGeneral.Internal

private theorem isOpen_finiteTrace_crossing {N : ℕ} (T R : Time) :
    IsOpen {p : Path (WFin N) |
      ∃ t ≤ T, embedUnscaled (p t) ∉ {a : OmegaPlus | gamma a ≤ R}} := by
  have he : {p : Path (WFin N) |
      ∃ t ≤ T, embedUnscaled (p t) ∉ {a : OmegaPlus | gamma a ≤ R}} =
      ⋃ t : Iic T, {p : Path (WFin N) | R < gamma (embedUnscaled (p t.val))} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.mem_Iic, not_le]
    constructor <;> rintro ⟨t, ht, hp⟩ <;> exact ⟨t, ht, hp⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    (continuous_gamma.comp (continuous_embedUnscaled.comp (continuous_eval_const t.val)))

/-- From any scaled start whose trace is below R, the smoothed residual
is small outside the bounded-trace exit and the martingale maximal event.
The error from finite immigration is bounded by the assumed rank cutoff. -/
theorem scaledPathLaw_smoothedMassResidual_crossing_le {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) {ε : ℝ} (hε : 0 < ε) (T R : Time) (hR : 0 < R)
    (hStart : gamma (embedScaled x) ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (hRank : (T : ℝ) * (R : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) * ε) ≤ δ / 2) :
    (scaledPathLaw F n x).toMeasure.real {p | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖} ≤
      8 * ε * (R : ℝ) * (T : ℝ) / δ ^ 2 +
        ((gamma (embedScaled x) : ℝ) + (T : ℝ) / 2) *
          Real.exp (max 0 (-η / 2) * (T : ℝ)) / (R : ℝ) := by
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  let y := multiplyFiniteRowByRank x
  have hy : scaleFiniteRow y = x := scale_multiplyFiniteRowByRank hN x
  have hxy : embedUnscaled y = embedScaled x := congrArg embedScaled hy
  let Q := faithfulBrownianMeasure N
  let D := faithfulFilteredBrownianBasis N
  obtain ⟨S, V, hV, hVX, hL⟩ := exists_closedParticleSolution_onBasis D
    (faithfulFilteredBrownianBasis_independent_paths N) η y
  let L (w : FaithfulBrownianSpace N) := embedUnscaledPath (V w)
  have hLm : Measurable L := measurable_embedUnscaledPath.comp hV
  have hmap : Q.map L = (scaledPathLaw F n x).toMeasure := by
    rw [← hy, scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw]
    change Q.map (embedUnscaledPath ∘ V) = (finiteMatrixSpectralPathKernel η N y).map embedUnscaledPath
    rw [← Measure.map_map measurable_embedUnscaledPath hV, hL]
  let U := finiteSmoothedMassSourceRow S
  let K := finiteSmoothedMassSourceNoise S ε
  let M := finiteSmoothedMassSourceMartingale S hε
  let G (t : Time) (w : FaithfulBrownianSpace N) : ℝ := ∑ i, U t w i
  have hG : ∀ᵐ w ∂Q, ∀ t, G t w = (gamma (L w t) : ℝ) := by
    filter_upwards [hVX] with w hw t
    change (∑ i, S.X t w i / (N : ℝ)) = (gamma (embedUnscaled (V w t)) : ℝ)
    rw [gamma_embedUnscaled, hw t, Finset.sum_div]
  have hG0 : ∀ᵐ w ∂Q, G 0 w = (gamma (embedScaled x) : ℝ) := by
    filter_upwards [S.initial] with w hw
    change (∑ i, S.X 0 w i / (N : ℝ)) = _
    rw [show S.X 0 w = y.val from hw, ← Finset.sum_div, ← gamma_embedUnscaled, hxy]
  let q (t : Time) (w : FaithfulBrownianSpace N) := 2 * (R : ℝ) - G t w
  let τ := boundedClosedExitTime q T
  have hqa : StronglyAdapted D.filtration q := by
    intro t
    apply stronglyMeasurable_const.sub
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ => by
      simpa only [U, finiteSmoothedMassSourceRow, div_eq_inv_mul] using
        ((continuous_apply i).comp_stronglyMeasurable (S.adapted t)).const_mul ((N : ℝ)⁻¹)
  have hqc : ∀ᵐ w ∂Q, Continuous (fun t => q t w) := by
    filter_upwards [S.continuous] with w hw
    apply continuous_const.sub
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw).div_const _
  have hcap : ∀ᵐ w ∂Q, ∀ r ≤ τ w, G r w ≤ 2 * (R : ℝ) := by
    filter_upwards [hqc, hG0] with w hc h0 r hr
    have hq0 : 0 ≤ q 0 w := by
      change 0 ≤ 2 * (R : ℝ) - G 0 w
      rw [h0]
      linarith only [NNReal.coe_le_coe.mpr hStart, R.coe_nonneg]
    exact sub_nonneg.mp (boundedClosedExitTime_nonneg_through q T w hc hq0 r hr)
  have hKbound : ∀ᵐ w ∂Q, ∀ r ≤ τ w, ∀ i, ‖K i r w‖ ≤ (⟨ε, hε.le⟩ : ℝ≥0) := by
    filter_upwards [ae_finiteSmoothedMassSourceNoise_bounds S hε] with w hw r _ i
    rw [Real.norm_of_nonneg (hw r i).1]
    exact (hw r i).2
  have hKenergy : ∀ᵐ w ∂Q, ∀ r ≤ τ w, (∑ i, K i r w ^ 2) ≤ 2 * ε * (R : ℝ) := by
    filter_upwards [hcap, ae_finiteSmoothedMassSourceNoise_sq_le_trace S hε] with w hc he r hr
    calc
      _ ≤ ε * G r w := he r
      _ ≤ 2 * ε * (R : ℝ) := by nlinarith only [mul_le_mul_of_nonneg_left (hc r hr) hε.le]
  let A := {p : Path OmegaPlus | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖}
  let B := {p : Path (WFin N) | ∃ t ≤ T, embedUnscaled (p t) ∉ {a : OmegaPlus | gamma a ≤ R}}
  let E := {w : FaithfulBrownianSpace N | ∃ t ≤ T, δ / 2 < ‖M (min t (τ w)) w‖}
  have hE : Q.real E ≤ (T : ℝ) * (2 * ε * (R : ℝ)) / (δ / 2) ^ 2 :=
    diagonalCoordinateIto_stopped_maximal_probability_le D K (finiteSmoothedMassSourceNoise_adapted S hε)
      (finiteSmoothedMassSourceNoise_continuous S hε) q hqa hqc T ⟨ε,hε.le⟩ _ (by positivity)
      hKbound hKenergy (by positivity)
  have hB : Q.real (V ⁻¹' B) ≤
      ((gamma (embedScaled x) : ℝ) + (T : ℝ) / 2) * Real.exp (max 0 (-η/2) * (T : ℝ)) / (R : ℝ) := by
    rw [Measure.real, ← Measure.map_apply hV (isOpen_finiteTrace_crossing T R).measurableSet, hL,
      ← hxy]
    exact finiteMatrixSpectralPathKernel_compact_containment hN η y T R hR
  have hTailU : ∀ᵐ w ∂Q, ∀ t, smoothedTraceTail ε (L w t) = finiteSmoothedMassTail ε (U t w) := by
    filter_upwards [hVX] with w hw t
    change smoothedTraceTail ε (embedScaled (scaleFiniteRow (V w t))) = _
    rw [smoothedTraceTail_embedScaled hε]
    simp [U, finiteSmoothedMassSourceRow, finiteSmoothedMassTail, finiteSmoothedMassCoefficient,
      scaleFiniteRow, hw t]
  have hDefectU : ∀ᵐ w ∂Q, ∀ t, smoothedMassDefect ε (L w t) = finiteSmoothedMass ε (U t w) := by
    filter_upwards [hVX] with w hw t
    change smoothedMassDefect ε (embedScaled (scaleFiniteRow (V w t))) = _
    rw [smoothedMassDefect_embedScaled]
    simp [U, finiteSmoothedMassSourceRow, finiteSmoothedMass, scaleFiniteRow, hw t]
  have hResidual : ∀ᵐ w ∂Q, ∀ t,
      smoothedMassResidual η ε t (L w) =
        M t w - massTimeIntegral (fun s => smoothedTraceTail ε (L w s)) t / (2 * (N : ℝ) * ε) := by
    filter_upwards [S.ae_finiteSmoothedMass_equation hN hε, hTailU, hDefectU] with w hw hTail hDefect t
    let a (r : ℝ) := smoothedTraceTail ε (L w r.toNNReal)
    have ha : Continuous a :=
      (continuous_smoothedTraceTail hε).comp ((L w).continuous.comp continuous_real_toNNReal)
    have hEq := hw t
    rw [← hDefect t, ← hDefect 0] at hEq
    have hIdrift : (fun r : ℝ => finiteSmoothedMassDrift η ε N
        (finiteSmoothedMassTail ε (finiteSmoothedMassSourceRow S r.toNNReal w))) =
        (fun r : ℝ => finiteSmoothedMassDrift η ε N (a r)) := by
      funext r
      rw [show finiteSmoothedMassTail ε (finiteSmoothedMassSourceRow S r.toNNReal w) = a r
        from (hTail r.toNNReal).symm]
    rw [hIdrift, ← intervalIntegral.integral_of_le t.coe_nonneg] at hEq
    change smoothedMassDefect ε (L w t) = smoothedMassDefect ε (L w 0) + M t w +
      (∫ r in (0 : ℝ)..(t : ℝ), finiteSmoothedMassDrift η ε N (a r)) at hEq
    have hI :
        (∫ r in (0 : ℝ)..(t : ℝ), finiteSmoothedMassDrift η ε N (a r)) =
          (t : ℝ) / 2 - (η / 2) * (∫ r in (0 : ℝ)..(t : ℝ), a r) -
          (∫ r in (0 : ℝ)..(t : ℝ), a r ^ 2) / (2 * ε) -
          (∫ r in (0 : ℝ)..(t : ℝ), a r) / (2 * (N : ℝ) * ε) := by
      simp only [finiteSmoothedMassDrift]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_div]
      · simp only [sub_zero, smul_eq_mul]
        ring
      all_goals (apply Continuous.intervalIntegrable; fun_prop)
    rw [hI] at hEq
    unfold smoothedMassResidual massTimeIntegral
    change smoothedMassDefect ε (L w t) - smoothedMassDefect ε (L w 0) - (t : ℝ) / 2 +
      (η / 2) * (∫ r in (0 : ℝ)..(t : ℝ), a r) + (∫ r in (0 : ℝ)..(t : ℝ), a r ^ 2) / (2*ε) = _
    linarith only [hEq]
  have hIn : ∀ᵐ w ∂Q, w ∈ L ⁻¹' A → w ∈ E ∪ V ⁻¹' B := by
    filter_upwards [hResidual, hG, hqc] with w hMw hGw hqw
    rintro ⟨t, ht, hδt⟩
    by_cases hb : V w ∈ B
    · exact Or.inr hb
    · have hP (s : Time) (hs : s ≤ T) : gamma (L w s) ≤ R := by
        by_contra! hh
        exact hb ⟨s, hs, not_le.mpr hh⟩
      have hτ : τ w = T := boundedClosedExitTime_eq_cap_of_positive q T w hqw fun s hs => by
        change 0 < 2 * (R : ℝ) - G s w
        rw [hGw s]
        linarith only [NNReal.coe_le_coe.mpr (hP s hs), NNReal.coe_pos.mpr hR]
      have hC : ‖massTimeIntegral (fun s => smoothedTraceTail ε (L w s)) t /
          (2 * (N : ℝ) * ε)‖ ≤ δ / 2 := by
        have hA : ‖massTimeIntegral (fun s => smoothedTraceTail ε (L w s)) t‖ ≤
            (R : ℝ) * (T : ℝ) := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := (t : ℝ)) (C := (R : ℝ))
            (f := fun r => smoothedTraceTail ε (L w r.toNNReal)) (by
              intro r hr
              rw [uIoc_of_le t.coe_nonneg] at hr
              rw [Real.norm_of_nonneg (smoothedTraceTail_nonneg hε _)]
              exact (smoothedTraceTail_le_gamma hε _).trans (NNReal.coe_le_coe.mpr
                (hP _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))))
          rw [sub_zero, abs_of_nonneg t.coe_nonneg] at h
          exact h.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) R.coe_nonneg)
        rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) * ε)]
        have h := div_le_div_of_nonneg_right hA (by positivity : 0 ≤ 2 * (N : ℝ) * ε)
        exact h.trans (by simpa only [mul_comm (R : ℝ) (T : ℝ)] using hRank)
      refine Or.inl ⟨t, ht, ?_⟩
      rw [hτ, min_eq_left ht]
      have ht' := norm_sub_le (M t w)
        (massTimeIntegral (fun s => smoothedTraceTail ε (L w s)) t / (2 * (N : ℝ) * ε))
      change δ < ‖smoothedMassResidual η ε t (L w)‖ at hδt
      rw [hMw t] at hδt
      linarith only [ht', hδt, hC]
  have hMeasure : Q.real (L ⁻¹' A) ≤ Q.real (E ∪ V ⁻¹' B) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hIn)
  change (scaledPathLaw F n x).toMeasure.real A ≤ _
  rw [← hmap, Measure.real, Measure.map_apply hLm (isOpen_smoothedMassResidual_crossing η hε T δ).measurableSet]
  have hFirst : (T : ℝ) * (2 * ε * (R : ℝ)) / (δ / 2) ^ 2 =
      8 * ε * (R : ℝ) * (T : ℝ) / δ ^ 2 := by ring
  exact hMeasure.trans ((measureReal_union_le _ _).trans (add_le_add (hE.trans_eq hFirst) hB))

end ISDE
