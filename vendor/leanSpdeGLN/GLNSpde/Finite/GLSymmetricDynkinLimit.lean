module

public import GLNSpde.Finite.ClosedLogContinuity
public import GLNSpde.Finite.GLSymmetricDynkin
public import GLNSpde.Stochastic.LocalMartingaleWeakLimit

/-! Compactly supported symmetric tests pass to the tied-positive entry
law. The martingale statement uses the continuous generator extension. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde

open Draft

variable {n : ℕ}

private theorem norm_glSymmetricResidual_le (θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) {Cf Cg : ℝ}
    (hCf : ∀ x, ‖f x‖ ≤ Cf) (hCg : ∀ x, ‖glSymmetricGenerator θ f x‖ ≤ Cg)
    (hCg0 : 0 ≤ Cg) (p : Path (WPlus n)) {t T : Time} (ht : t ≤ T) :
    ‖glSymmetricResidual θ f hf p t‖ ≤ Cf + Cf + (T : ℝ) * Cg := by
  change ‖f (p t).val - f (p 0).val - timeIntegral (fun r => glSymmetricGenerator θ f (p r).val) t‖ ≤ _
  have hI : ‖timeIntegral (fun r => glSymmetricGenerator θ f (p r).val) t‖ ≤ (T : ℝ) * Cg := by
    unfold timeIntegral
    have hb : ∀ r ∈ uIoc (0 : ℝ) (t : ℝ), ‖glSymmetricGenerator θ f (p r.toNNReal).val‖ ≤ Cg :=
      fun r _ => hCg (p r.toNNReal).val
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by
      rw [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm Cg]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hCg0)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hCf _) (hCf _))) hI)

/-- For compactly supported tests the Dynkin local martingale is an
actual martingale, since it is deterministically bounded on each compact
time window. -/
theorem glSymmetricResidual_martingale_of_local (θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y)
    (μ : PathLaw (WPlus n))
    (h : isLocalMartingale (μ : Measure (Path (WPlus n))) pathFiltration
      (fun t p => glSymmetricResidual θ f hf p t)) :
    Martingale (fun t p => glSymmetricResidual θ f hf p t) pathFiltration (μ : Measure (Path (WPlus n))) := by
  let X : Process (Path (WPlus n)) ℝ := fun t p => glSymmetricResidual θ f hf p t
  have ha : StronglyAdapted pathFiltration X := fun t => (glSymmetricResidual_adapted θ f hf t).stronglyMeasurable
  have hC (p : Path (WPlus n)) : Continuous (fun t => X t p) := (glSymmetricResidual θ f hf p).continuous
  have hgc : HasCompactSupport (glSymmetricGenerator θ f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_glSymmetricGenerator_subset θ f hf hs)
  obtain ⟨C₁, h₁⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C₂, h₂⟩ := hgc.exists_bound_of_continuous (continuous_glSymmetricGenerator θ f hf)
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h₂ 0)
  refine ⟨ha, ?_⟩
  intro s t hst
  let σ : Path (WPlus n) → WithTop Time := fun _ => t
  have hMt : Martingale (stoppedProcess X σ) pathFiltration (μ : Measure (Path (WPlus n))) :=
    martingale_stoppedLocal_of_uniformBound ha hC h (isStoppingTime_const pathFiltration t)
      (C₁ + C₁ + (t : ℝ) * C₂) (fun p u hu =>
        norm_glSymmetricResidual_le θ f hf h₁ h₂ hC₂ p (WithTop.coe_le_coe.mp hu))
  have hTs : stoppedProcess X σ s = X s := funext fun p =>
    stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hst)
  have hTt : stoppedProcess X σ t = X t := funext fun p =>
    stoppedProcess_eq_of_le (show (t : WithTop Time) ≤ σ p from le_rfl)
  change (μ : Measure (Path (WPlus n)))[X t | pathFiltration s] =ᵐ[(μ : Measure (Path (WPlus n)))] X s
  rw [← hTs, ← hTt]
  exact hMt.condExp_ae_eq hst

/-- The actual tied-positive path law satisfies the compact symmetric
Dynkin martingale problem. The coordinate SDE at positive ties is a
separate assertion. -/
theorem closedPositivePathProbability_glSymmetricResidual_martingale (θ : ℝ)
    (a : Fin n → ℝ) (ha : Monotone a) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) :
    Martingale (fun t p => glSymmetricResidual θ f hf p t) pathFiltration
      (closedPositivePathProbability θ a ha : Measure (Path (WPlus n))) := by
  apply glSymmetricResidual_martingale_of_local θ f hf hc hs
  exact isLocalMartingale_of_weakLimit (strictLogRowApprox_positivePathLaw_tendsto θ a ha)
    (glSymmetricResidual θ f hf) (glSymmetricResidual_continuous θ f hf)
    (glSymmetricResidual_adapted θ f hf) (glSymmetricResidual_zero θ f hf)
    (fun k => finiteGL_glSymmetricResidual_isLocalMartingale θ _
      (strictCanonicalPhysicalLaw_solvesSDE_proved θ (strictLogRowApprox a ha k)) f hf hc hs)

end GLNSpde
