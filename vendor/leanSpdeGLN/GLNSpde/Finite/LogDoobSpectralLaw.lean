module

public import GLNSpde.Finite.LogDoobSpectralIto
public import GLNSpde.Finite.LogDoobCutoff
public import GLNSpde.Stochastic.BoundedStoppingDensity

/-! Localization of the exact tilted trigonometric martingales. Both the
reference stochastic integrals and the subsequent stopped change of measure
use the original Brownian filtration. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

def glLogCutoffSpectralTest (θ : ℝ) (x ξ : Fin n → ℝ) (k : ℕ) (g : ℝ → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (glLogProjectionVariance ξ * (t : ℝ) / 2) *
    g (glLogPhase θ x ξ (glLogCutoffCorrection k) t ω)

private theorem exp_discount_norm_le (c : ℝ) {t T : Time} (ht : t ≤ T) :
    ‖Real.exp (-c * (t : ℝ))‖ ≤ Real.exp (|c| * (T : ℝ)) := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (neg_le_abs c) t.coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg _))

private theorem stoppedProcess_time_apply {Ω : Type*} (M : Time → Ω → ℝ) (τ : Ω → Time)
    (t : Time) (ω : Ω) :
    stoppedProcess M (fun ω => (τ ω : WithTop Time)) t ω = M (min t (τ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

set_option backward.isDefEq.respectTransparency false in
/-- The cutoff spectral test is a genuine true martingale under the actual
finite-horizon Doob law, when stopped at the strict compact exit. -/
theorem glLogCutoffSpectral_stopped_martingale (θ : ℝ) (x : StrictY n) (ξ : Fin n → ℝ)
    (T : Time) (k : ℕ) (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1) :
    Martingale (stoppedProcess (glLogCutoffSpectralTest θ x.val ξ k g)
      (fun ω => (glLogStrictCutoff θ x.val T k ω : WithTop Time)))
      (constructedLogBrownianFiltration n) (constructedLogDoobMeasure θ x T) := by
  let P := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let X := constructedIndependentLogBrownian θ x.val
  let corr := glLogCutoffCorrection (n := n) k
  let U := glLogPhase θ x.val ξ corr
  let V := glLogSpectralVandermonde θ x.val ξ corr g
  let R := glLogSpectralError θ x.val ξ corr dg
  let J := glLogSpectralNoise θ x.val ξ corr g dg
  let c := glLogSpectralRate θ ξ
  let τ := glLogStrictCutoff θ x.val T k
  let σ := fun ω => (τ ω : WithTop Time)
  let Y := glLogCutoffSpectralTest θ x.val ξ k g
  let D := glLogKilledDensity θ x
  let a := glLogVandermonde x.val
  let H : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω =>
    V t ω - a * g 0 - adaptedTimePrimitive R t ω
  have hhc := continuous_glLogCutoffCorrection (n := n) k
  have hdc : Continuous dg := continuous_iff_continuousAt.mpr fun q => (hdg q).continuousAt
  have hXa := constructedIndependentLogBrownian_adapted θ x.val
  have hUa := glLogPhase_adapted θ x.val ξ hhc
  have hUc := glLogPhase_continuous θ x.val ξ hhc
  have hXc := constructedIndependentLogBrownian_continuous θ x.val
  have hτ := glLogStrictCutoff_isStoppingTime θ x.val T k
  have hτT (ω : ConstructedLogBrownianSpace n) : τ ω ≤ T := glLogStrictCutoff_le θ x.val T k ω
  have hRc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => R t ω) := by
    apply ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hdc.comp (hUc ω))).mul
    apply continuous_finsetSum
    intro j _
    apply Continuous.const_mul
    exact ((vectorPartial_continuous _ contDiff_glLogVandermonde j).comp (hXc ω)).sub
      ((continuous_glLogVandermonde.comp (hXc ω)).mul
        (((continuous_apply j).comp hhc).comp (hXc ω)))
  have hRa : StronglyAdapted F R := fun t =>
    ((hdc.comp_stronglyMeasurable (hUa t)).const_mul _).mul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        (((vectorPartial_continuous _ contDiff_glLogVandermonde j).comp_stronglyMeasurable
          (hXa t)).sub
          ((continuous_glLogVandermonde.comp_stronglyMeasurable (hXa t)).mul
            (((continuous_apply j).comp hhc).comp_stronglyMeasurable (hXa t)))).const_mul _)
  have hVa : StronglyAdapted F V := fun t =>
    ((continuous_glLogVandermonde.comp_stronglyMeasurable (hXa t)).mul
      (hgc.continuous.comp_stronglyMeasurable (hUa t))).const_mul _
  have hVc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => V t ω) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((continuous_glLogVandermonde.comp (hXc ω)).mul (hgc.continuous.comp (hUc ω)))
  have hH0 (ω : ConstructedLogBrownianSpace n) : H 0 ω = 0 := by
    simp [H, V, a, glLogSpectralVandermonde, adaptedTimePrimitive_zero]
  have hHa : StronglyAdapted F H :=
    fun t => ((hVa t).sub stronglyMeasurable_const).sub
      (adaptedTimePrimitive_stronglyAdapted F R hRa t)
  have hHc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => H t ω) := by
    apply ((hVc ω).sub continuous_const).sub
    rw [funext (adaptedTimePrimitive_eq_integral R ω (hRc ω))]
    exact timeIntegralPrimitive_continuous _ fun s t =>
      ((hRc ω).comp continuous_real_toNNReal).intervalIntegrable s t
  obtain ⟨hJa, hJc, hIto⟩ := glLogSpectralVandermonde_ito θ x.val ξ hhc g dg hgc hg hdg hgb hdgb
  have hI (t : Time) : H t =ᵐ[P] fun ω =>
      ∑ j, driverIto (logBrownianFamily n) j (J j) (hJa j) (hJc j) t ω := by
    filter_upwards [hIto] with ω hω
    change V t ω - a * g 0 - adaptedTimePrimitive R t ω = _
    rw [adaptedTimePrimitive_eq_integral R ω (hRc ω), hω t, add_sub_cancel_right]
  let ball := Metric.closedBall (0 : Fin n → ℝ) ((k : ℝ) + 1)
  have hball : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hball.exists_bound_of_continuousOn continuous_glLogVandermonde.continuousOn
  choose E hE using fun j : Fin n => hball.exists_bound_of_continuousOn
    (vectorPartial_continuous _ contDiff_glLogVandermonde j).continuousOn
  let cap := Real.exp (|c| * (T : ℝ)) * (|C| * (∑ j, ‖ξ j‖) + ∑ j, |E j|)
  obtain ⟨N, hN⟩ := exists_nat_ge cap
  have hJb : ∀ᵐ ω ∂P, 0 < τ ω → ∀ j t, t ≤ τ ω → ‖J j t ω‖ ≤ (N : ℝ) := by
    refine ae_of_all _ fun ω hp j t ht => ?_
    have hXt : X t ω ∈ ball := by
      change dist (X t ω) 0 ≤ (k : ℝ) + 1
      rw [dist_zero_right]
      exact (glLogStrictCutoff_bounds θ x.val T k ω hp ht).1
    have htime : t ≤ T := ht.trans (hτT ω)
    have hξ : ‖ξ j‖ ≤ ∑ i, ‖ξ i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (ξ i)) (Finset.mem_univ j)
    have hEj : ‖vectorPartial glLogVandermonde j (X t ω)‖ ≤ ∑ i, |E i| :=
      (hE j _ hXt).trans ((le_abs_self (E j)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (E i)) (Finset.mem_univ j)))
    change ‖Real.exp (-c * (t : ℝ)) *
      (glLogVandermonde (X t ω) * (dg (U t ω) * ξ j) +
        g (U t ω) * vectorPartial glLogVandermonde j (X t ω))‖ ≤ _
    apply le_trans _ hN
    rw [norm_mul]
    apply mul_le_mul (exp_discount_norm_le c htime) _ (norm_nonneg _) (Real.exp_nonneg _)
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul, norm_mul]
      apply mul_le_mul ((hC _ hXt).trans (le_abs_self C)) _ (by positivity) (abs_nonneg _)
      simpa only [one_mul] using
        (mul_le_mul (hdgb (U t ω)) hξ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
    · rw [norm_mul]
      simpa only [one_mul] using
        (mul_le_mul (hgb (U t ω)) hEj (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
  have hM := martingale_stopped_of_finite_ito (logBrownianFamily n) H hHa hHc hH0 J hJa hJc
    hI τ hτ N hJb
  have hYa : StronglyAdapted F Y := fun t => (hgc.continuous.comp_stronglyMeasurable (hUa t)).const_mul _
  have hYc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => Y t ω) :=
    (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).div_const 2)).mul
      (hgc.continuous.comp (hUc ω))
  have hVeq (ω : ConstructedLogBrownianSpace n) {t : Time} (ht : t ≤ τ ω) :
      a⁻¹ * V t ω = D t ω * Y t ω := by
    have hs := glLogStrictCutoff_survival θ x T k ω ht
    have hs' : ω ∈ (collisionEvent X t)ᶜ := hs
    change a⁻¹ * V t ω = (collisionEvent X t)ᶜ.indicator (glLogSignedDensity θ x t) ω * Y t ω
    rw [indicator_of_mem hs']
    change a⁻¹ * (Real.exp (-c * (t : ℝ)) * (glLogVandermonde (X t ω) * g (U t ω))) =
      Real.exp (-glVandermondeRate θ n * (t : ℝ)) * glLogVandermonde (X t ω) / a *
        (Real.exp (glLogProjectionVariance ξ * (t : ℝ) / 2) * g (U t ω))
    have he : Real.exp (-c * (t : ℝ)) = Real.exp (-glVandermondeRate θ n * (t : ℝ)) *
        Real.exp (glLogProjectionVariance ξ * (t : ℝ) / 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c, glLogSpectralRate]
      ring
    rw [he]
    ring
  have hR0 (ω : ConstructedLogBrownianSpace n) {t : Time} (ht : t ≤ τ ω) :
      adaptedTimePrimitive R t ω = 0 := by
    by_cases hp : 0 < τ ω
    · rw [adaptedTimePrimitive_eq_integral R ω (hRc ω)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hrτ : r.toNNReal ≤ τ ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      have hf := (glLogStrictCutoff_bounds θ x.val T k ω hp hrτ).2
      simp only [R, glLogSpectralError, corr, glLogCutoffCorrection_mul k _ _ hf,
        sub_self, mul_zero, Finset.sum_const_zero]
    · have hz : t = 0 := le_antisymm (ht.trans (le_of_not_gt hp)) bot_le
      simp [hz, adaptedTimePrimitive_zero]
  have hProd : Martingale (stoppedProcess (fun t ω => D t ω * Y t ω) σ) F P := by
    have hplus := hM.add (martingale_const F P (a * g 0))
    have hscale := hplus.smul a⁻¹
    have hPa : StronglyAdapted F (fun t ω => D t ω * Y t ω) :=
      fun t => (glLogKilledDensity_adapted θ x t).mul (hYa t)
    have hPc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => D t ω * Y t ω) :=
      (glLogKilledDensity_continuous θ x ω).mul (hYc ω)
    apply hscale.congr (hPa.stoppedProcess hPc hτ)
    intro t
    refine ae_of_all _ fun ω => ?_
    change a⁻¹ * (stoppedProcess H σ t ω + a * g 0) = stoppedProcess (fun t ω => D t ω * Y t ω) σ t ω
    rw [stoppedProcess_time_apply H τ, stoppedProcess_time_apply (fun t ω => D t ω * Y t ω) τ]
    change a⁻¹ * (V (min t (τ ω)) ω - a * g 0 -
      adaptedTimePrimitive R (min t (τ ω)) ω + a * g 0) = _
    rw [hR0 ω (min_le_right _ _), sub_zero, sub_add_cancel]
    exact hVeq ω (min_le_right _ _)
  let Ctest := Real.exp (glLogProjectionVariance ξ * (T : ℝ) / 2)
  have hvar : 0 ≤ glLogProjectionVariance ξ := by unfold glLogProjectionVariance; positivity
  have hbound : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess Y σ t ω‖ ≤ Ctest := by
    refine ae_of_all _ fun ω t => ?_
    rw [stoppedProcess_time_apply Y τ]
    change ‖Real.exp (glLogProjectionVariance ξ * (↑(min t (τ ω)) : ℝ) / 2) *
      g (U (min t (τ ω)) ω)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_nonneg _)).trans
    rw [mul_one, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (min_le_right t (τ ω)).trans (hτT ω)) hvar) (by norm_num)
  exact martingale_stopped_of_density_of_le_horizon (glLogKilledDensity_martingale θ x)
    (glLogKilledDensity_continuous θ x) T (constructedLogDoobMeasure θ x T)
    (constructedLogDoobMeasure_eq_withDensity θ x T)
    (ae_of_all _ (glLogKilledDensity_nonneg θ x T)) Y hYa hYc σ hτ
    (fun ω => WithTop.coe_le_coe.mpr (hτT ω)) hProd Ctest (Real.exp_nonneg _) hbound

end GLNSpde
