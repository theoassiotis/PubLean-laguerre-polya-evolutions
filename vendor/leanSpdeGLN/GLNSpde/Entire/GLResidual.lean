module

public import GLNSpde.Entire.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The canonical residual and its filtration. This construction makes the
common all-time, all-spectral equation literal on entire-function paths. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal Interval

namespace GLNSpde

open Draft

section PathFiltration

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

theorem pathFiltration_measurable_eval (s t : Time) (hst : s ≤ t) :
    Measurable[pathFiltration t] (fun p : Path S => p s) :=
  measurable_iff_comap_le.mpr
    (le_iSup_of_le (⟨s, hst⟩ : Iic t) le_rfl)

theorem pathFiltration_comap_le {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (Y : Ω → Path S)
    (hY : ∀ t, Measurable[F t] (fun ω => Y ω t)) (t : Time) :
    (@pathFiltration S _ _ _ t).comap Y ≤ F t := by
  change (⨆ r : Iic t, MeasurableSpace.comap (fun p : Path S => p r.1) ‹MeasurableSpace S›).comap Y ≤ F t
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro r
  rw [MeasurableSpace.comap_comp]
  exact ((hY r.1).mono (F.mono r.2) le_rfl).comap_le

omit [MeasurableSpace S] [BorelSpace S] in
/-- Time-integrating a continuous observation is continuous in time and path. -/
theorem continuous_path_timeIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : S → E} (hg : Continuous g) :
    Continuous (fun q : Path S × Time => timeIntegral (fun r => g (q.1 r)) q.2) := by
  unfold timeIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · exact hg.comp (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_real_toNNReal.comp continuous_snd)))
  · exact NNReal.continuous_coe.comp continuous_snd

theorem pathFiltration_measurable_timeIntegral
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {g : S → E} (hg : Continuous g) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path S => timeIntegral (fun r => g (p r)) t) := by
  let R (p : Path S) : Path E :=
    ⟨fun s => g (p (min s t)), hg.comp (p.continuous.comp (continuous_id.min continuous_const))⟩
  have hR : Measurable[pathFiltration t] R := by
    let : MeasurableSpace (Path S) := pathFiltration t
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hg.measurable.comp (pathFiltration_measurable_eval (min s t) t (min_le_right _ _))
  have hc : Continuous (fun p : Path E => timeIntegral (fun r => p r) t) :=
    (continuous_path_timeIntegral continuous_id).comp (continuous_id.prodMk continuous_const)
  have he : (fun p : Path S => timeIntegral (fun r => R p r) t) =
      fun p => timeIntegral (fun r => g (p r)) t := by
    funext p
    unfold timeIntegral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    change g (p (min r.toNNReal t)) = g (p r.toNNReal)
    rw [min_eq_left hrt]
  rw [← he]
  exact hc.measurable.comp hR

end PathFiltration

/-- Apply the GL drift to a path of positive entire functions. -/
noncomputable def glDriftPath (θ : ℝ) (p : Path LPPlus) : Path Entire :=
  (⟨fun f : LPPlus => glDriftEntire θ f.1,
    (continuous_glDriftEntire θ).comp continuous_subtype_val⟩ : C(LPPlus, Entire)).comp p

theorem continuous_glDriftPath (θ : ℝ) : Continuous (glDriftPath θ) :=
  ContinuousMap.continuous_postcomp _

/-- The polynomial SPDE martingale candidate at a time, as an entire function. -/
noncomputable def glResidualAt (θ : ℝ) (p : Path LPPlus) (t : Time) : Entire := by
  let q := entireTimeIntegral (glDriftPath θ p) t
  have hd : Differentiable ℂ (fun z => (p t).1.1 z - (p 0).1.1 z - q.1 z) :=
    ((p t).1.2.sub (p 0).1.2).sub q.2
  exact ⟨⟨_, hd.continuous⟩, hd⟩

theorem glResidualAt_eval (θ : ℝ) (p : Path LPPlus) (t : Time) (z : ℂ) :
    (glResidualAt θ p t).1 z =
      (p t).1.1 z - (p 0).1.1 z - timeIntegral (fun r => glDrift θ (p r).1.1 z) t := rfl

theorem continuous_glResidualAt (θ : ℝ) :
    Continuous (fun q : Path LPPlus × Time => glResidualAt θ q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (Path LPPlus × Time) × ℂ =>
    (glResidualAt θ q.1.1 q.1.2).1 q.2)
  simp_rw [glResidualAt_eval]
  have he (g : (Path LPPlus × Time) × ℂ → Time) (hg : Continuous g) :
      Continuous (fun q : (Path LPPlus × Time) × ℂ => (q.1.1 (g q)).1.1 q.2) :=
    continuous_entire_eval.comp
      ((continuous_subtype_val.comp
        (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hg))).prodMk
          continuous_snd)
  have hi : Continuous (fun q : (Path LPPlus × Time) × ℂ =>
      timeIntegral (fun r => glDrift θ (q.1.1 r).1.1 q.2) q.1.2) :=
    continuous_entire_timeIntegral_eval.comp
      (((continuous_glDriftPath θ).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact ((he _ (continuous_snd.comp continuous_fst)).sub (he _ continuous_const)).sub hi

/-- An entire-valued path version of the canonical equation residual. -/
noncomputable def glResidualPath (θ : ℝ) (p : Path LPPlus) : Path Entire :=
  ⟨glResidualAt θ p, (continuous_glResidualAt θ).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_glResidualPath (θ : ℝ) : Continuous (glResidualPath θ) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_glResidualAt θ)

theorem glResidualPath_eval (θ : ℝ) (p : Path LPPlus) (t : Time) (z : ℂ) :
    (glResidualPath θ p t).1 z =
      (p t).1.1 z - (p 0).1.1 z - timeIntegral (fun r => glDrift θ (p r).1.1 z) t := rfl

theorem glResidualPath_eval_zero (θ : ℝ) (p : Path LPPlus) (z : ℂ) :
    (glResidualPath θ p 0).1 z = 0 := by
  rw [glResidualPath_eval]
  simp [timeIntegral]

theorem measurable_glResidual_eval (θ : ℝ) (t : Time) (z : ℂ) :
    Measurable[pathFiltration t] (fun p => (glResidualPath θ p t).1 z) := by
  simp_rw [glResidualPath_eval]
  have hg : Continuous (fun f : LPPlus => glDrift θ f.1.1 z) :=
    (continuous_eval_const z).comp
      (continuous_subtype_val.comp
        ((continuous_glDriftEntire θ).comp continuous_subtype_val))
  have he (s : Time) (hst : s ≤ t) : Measurable[pathFiltration t] (fun p : Path LPPlus => (p s).1.1 z) :=
    ((continuous_eval_const z).comp
      (continuous_subtype_val.comp continuous_subtype_val)).measurable.comp
        (pathFiltration_measurable_eval s t hst)
  exact ((he t le_rfl).sub (he 0 bot_le)).sub (pathFiltration_measurable_timeIntegral hg t)

end GLNSpde
