module

public import GLNSpde.Draft.Processes
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Compact-open differentiation and integration of entire paths, used in
the finite martingale of Proposition 2.17 and the passage to Proposition 2.18. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal Interval

namespace GLNSpde

open Draft

theorem differentiable_deriv_entire (f : Entire) : Differentiable ℂ (deriv f.1) :=
  Differentiable.deriv (show Differentiable ℂ (f.1 : ℂ → ℂ) from f.2)

/-- Differentiation on entire functions in their compact-open topology. -/
noncomputable def entireDeriv (f : Entire) : Entire := by
  have h := differentiable_deriv_entire f
  exact ⟨⟨deriv f.1, h.continuous⟩, h⟩

theorem continuous_entireDeriv : Continuous entireDeriv := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro f
  have hf : Tendsto (Subtype.val : Entire → C(ℂ, ℂ)) (𝓝 f) (𝓝 f.1) :=
    continuous_subtype_val.continuousAt
  have hloc : TendstoLocallyUniformlyOn (fun g : Entire => (g.1 : ℂ → ℂ)) f.1 (𝓝 f) univ := by
    rw [tendstoLocallyUniformlyOn_univ]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hf
  have h := hloc.deriv (Eventually.of_forall fun g => g.2.differentiableOn) isOpen_univ
  apply ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
  rw [tendstoLocallyUniformlyOn_univ] at h
  exact h

/-- Joint evaluation in the entire-function compact-open topology. -/
theorem continuous_entire_eval : Continuous (fun p : Entire × ℂ => p.1.1 p.2) :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Expose the GL drift as an operator on the entire-function space. -/
noncomputable def glDriftEntire (θ : ℝ) (f : Entire) : Entire := by
  have h : Differentiable ℂ (glDrift θ f.1) := by
    unfold glDrift deriv₂
    exact ((differentiable_const _).mul differentiable_id).mul (entireDeriv f).2 |>.sub
      ((((differentiable_id.pow 2).div_const 2).mul (entireDeriv (entireDeriv f)).2))
  exact ⟨⟨glDrift θ f.1, h.continuous⟩, h⟩

theorem continuous_glDriftEntire (θ : ℝ) : Continuous (glDriftEntire θ) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Entire × ℂ => glDrift θ p.1.1 p.2)
  unfold glDrift deriv₂
  have h₁ : Continuous (fun p : Entire × ℂ => deriv p.1.1 p.2) :=
    continuous_entire_eval.comp
      ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun p : Entire × ℂ => deriv (deriv p.1.1) p.2) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp continuous_fst).prodMk continuous_snd)
  exact ((continuous_const.mul continuous_snd).mul h₁).sub
    (((continuous_snd.pow 2).div_const 2).mul h₂)

/-- Joint continuity of the time integral as the path, time and spectral
point vary. -/
theorem continuous_entire_timeIntegral_eval :
    Continuous (fun q : Path Entire × Time × ℂ =>
      timeIntegral (fun r => (q.1 r).1 q.2.2) q.2.1) := by
  unfold timeIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · let Y := Path Entire × Time × ℂ
    have hpath : Continuous (fun p : Y × ℝ => p.1.1 p.2.toNNReal) :=
      continuous_eval.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd))
    exact continuous_entire_eval.comp
      (hpath.prodMk ((continuous_snd.comp continuous_snd).comp continuous_fst))
  · exact NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)

/-- Spectral differentiation commutes with time integration along an entire path. -/
theorem hasDerivAt_entire_timeIntegral (p : Path Entire) (t : Time) (z : ℂ) :
    HasDerivAt (fun w => timeIntegral (fun r => (p r).1 w) t)
      (timeIntegral (fun r => deriv (p r).1 z) t) z := by
  let F : ℂ → ℝ → ℂ := fun w r => (p r.toNNReal).1 w
  let D : ℂ → ℝ → ℂ := fun w r => (entireDeriv (p r.toNNReal)).1 w
  have hP := p.continuous.comp continuous_real_toNNReal
  have hF : Continuous (Function.uncurry F) :=
    continuous_entire_eval.comp ((hP.comp continuous_snd).prodMk continuous_fst)
  have hD : Continuous (Function.uncurry D) :=
    continuous_entire_eval.comp
      ((continuous_entireDeriv.comp (hP.comp continuous_snd)).prodMk continuous_fst)
  have hK : IsCompact (Metric.closedBall z 1 ×ˢ [[(0 : ℝ), (t : ℝ)]]) :=
    (isCompact_closedBall z 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hFz (w : ℂ) : Continuous (F w) := hF.comp (continuous_const.prodMk continuous_id)
  have hDz : Continuous (D z) := hD.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => C) (a := 0) (b := (t : ℝ))
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun w => (hFz w).stronglyMeasurable.aestronglyMeasurable)
    ((hFz z).intervalIntegrable 0 t) hDz.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun r hr w hw =>
      hC (w, r) ⟨Metric.ball_subset_closedBall hw, uIoc_subset_uIcc hr⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ w _ => ((p r.toNNReal).2 w).hasDerivAt)
  exact h.2

theorem differentiable_entire_timeIntegral (p : Path Entire) (t : Time) :
    Differentiable ℂ (fun z => timeIntegral (fun r => (p r).1 z) t) :=
  fun z => (hasDerivAt_entire_timeIntegral p t z).differentiableAt

/-- Time integration yields an entire function at each time, continuously
in the input path and time. -/
noncomputable def entireTimeIntegral (p : Path Entire) (t : Time) : Entire :=
  let h := differentiable_entire_timeIntegral p t
  ⟨⟨fun z => timeIntegral (fun r => (p r).1 z) t, h.continuous⟩, h⟩

theorem continuous_entireTimeIntegral :
    Continuous (fun q : Path Entire × Time => entireTimeIntegral q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_entire_timeIntegral_eval.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

end GLNSpde
