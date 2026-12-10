module

public import GLNSpde.Draft.Processes
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiation of a spectral time integral on a disk where the
entire paths are uniformly nonvanishing over the given prefix. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace GLNSpde

open Draft

private theorem hasDerivAt_timeIntegral_of_spectralDeriv {U : Set ℂ} (hU : IsOpen U)
    (T : Time) (F D : ℂ → Time → ℂ)
    (hF : ContinuousOn (fun q : ℂ × Time => F q.1 q.2) (U ×ˢ Iic T))
    (hD : ContinuousOn (fun q : ℂ × Time => D q.1 q.2) (U ×ˢ Iic T))
    (hDiff : ∀ r ≤ T, ∀ w ∈ U, HasDerivAt (fun a => F a r) (D w r) w)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun w => timeIntegral (F w) T) (timeIntegral (D z) T) z := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU z hz
  let δ := ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hBall : Metric.closedBall z δ ⊆ U := by
    intro w hw
    apply hρU
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hρ))
  let c (r : ℝ) := min r.toNNReal T
  let e (q : ℂ × ℝ) : ℂ × Time := (q.1, c q.2)
  have he : ContinuousOn e (U ×ˢ (univ : Set ℝ)) :=
    (continuous_fst.prodMk ((continuous_real_toNNReal.min continuous_const).comp continuous_snd)).continuousOn
  have heU : MapsTo e (U ×ˢ (univ : Set ℝ)) (U ×ˢ Iic T) :=
    fun q hq => ⟨hq.1, min_le_right _ _⟩
  have hFc : ContinuousOn (fun q : ℂ × ℝ => F q.1 (c q.2)) (U ×ˢ (univ : Set ℝ)) :=
    hF.comp' (f := e) he heU
  have hDc : ContinuousOn (fun q : ℂ × ℝ => D q.1 (c q.2)) (U ×ˢ (univ : Set ℝ)) :=
    hD.comp' (f := e) he heU
  have hTime (w : ℂ) (hw : w ∈ U) (G : ℂ → ℝ → ℂ)
      (hG : ContinuousOn (fun q : ℂ × ℝ => G q.1 q.2) (U ×ˢ (univ : Set ℝ))) : Continuous (G w) := by
    have hPair : Continuous (fun r : ℝ => (w, r)) := continuous_const.prodMk continuous_id
    have hMap : MapsTo (fun r : ℝ => (w, r)) univ (U ×ˢ (univ : Set ℝ)) :=
      fun r _ => ⟨hw, mem_univ r⟩
    exact continuousOn_univ.mp (hG.comp' hPair.continuousOn hMap)
  have hFt (w : ℂ) (hw : w ∈ U) : Continuous (fun r : ℝ => F w (c r)) :=
    hTime w hw (fun a r => F a (c r)) hFc
  have hDt : Continuous (fun r : ℝ => D z (c r)) := hTime z hz (fun a r => D a (c r)) hDc
  have hK : IsCompact (Metric.closedBall z δ ×ˢ [[(0 : ℝ), (T : ℝ)]]) :=
    (isCompact_closedBall z δ).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hDc.mono (fun q hq => ⟨hBall hq.1, mem_univ q.2⟩))
  have hNbr : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z δ := Metric.ball_mem_nhds z hδ
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun w r => F w (c r)) (F' := fun w r => D w (c r))
    (bound := fun _ => C) (a := 0) (b := (T : ℝ)) hNbr
    (hNbr.mono fun w hw => (hFt w (hBall (Metric.ball_subset_closedBall hw))).stronglyMeasurable.aestronglyMeasurable)
    ((hFt z hz).intervalIntegrable 0 T) hDt.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun r hr w hw => hC (w, r) ⟨Metric.ball_subset_closedBall hw, uIoc_subset_uIcc hr⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ w hw => hDiff (c r) (min_le_right _ _) w (hBall (Metric.ball_subset_closedBall hw)))).2
  have hClamp (G : Time → ℂ) : (∫ r in (0 : ℝ)..(T : ℝ), G (c r)) = timeIntegral G T := by
    unfold timeIntegral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    exact congrArg G (min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  have hIntegral : (fun w => ∫ r in (0 : ℝ)..(T : ℝ), F w (c r)) = fun w => timeIntegral (F w) T :=
    funext fun w => hClamp (F w)
  rw [hIntegral, hClamp (D z)] at h
  exact h

/-- If the path is nonvanishing on an open spectral set throughout the
time prefix, a jointly continuous holomorphic coefficient can be
differentiated under the time integral there. -/
theorem hasDerivAt_entireTimeIntegral_of_zeroFree {U : Set ℂ} (hU : IsOpen U) (p : Path Entire) (T : Time)
    (A : Entire → ℂ → ℂ)
    (hA : ContinuousOn (fun q : Entire × ℂ => A q.1 q.2) {q | q.1.val q.2 ≠ 0})
    (hD : ContinuousOn (fun q : Entire × ℂ => deriv (A q.1) q.2) {q | q.1.val q.2 ≠ 0})
    (hDiff : ∀ (f : Entire) (z : ℂ), f.val z ≠ 0 → DifferentiableAt ℂ (A f) z)
    (hZeroFree : ∀ r ≤ T, ∀ z ∈ U, (p r).val z ≠ 0)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun w => timeIntegral (fun r => A (p r) w) T)
      (timeIntegral (fun r => deriv (A (p r)) z) T) z := by
  let e (q : ℂ × Time) : Entire × ℂ := (p q.2, q.1)
  have he : ContinuousOn e (U ×ˢ Iic T) :=
    ((p.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
  have heU : MapsTo e (U ×ˢ Iic T) {q | q.1.val q.2 ≠ 0} :=
    fun q hq => hZeroFree q.2 hq.2 q.1 hq.1
  exact hasDerivAt_timeIntegral_of_spectralDeriv hU T (fun w r => A (p r) w)
    (fun w r => deriv (A (p r)) w) (hA.comp' (f := e) he heU) (hD.comp' (f := e) he heU)
    (fun r hr w hw => (hDiff (p r) w (hZeroFree r hr w hw)).hasDerivAt) z hz

end GLNSpde
