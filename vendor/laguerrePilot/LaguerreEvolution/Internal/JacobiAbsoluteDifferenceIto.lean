module

public import LaguerreEvolution.Internal.JacobiSmoothDifferenceIto
public import LaguerreEvolution.Internal.JacobiSignNoise
public import LaguerreEvolution.Internal.AbsoluteDriftLimit
public import LaguerreEvolution.Internal.DominatedItoTerminalLimit
import Mathlib.Tactic

/-! Exact absolute-value Itô for two actual cube-valued SDE representations
with the same Brownian driver. All drift and stochastic limits are produced;
no drift expectation, local-time or approximation-limit premise is added. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_absolute_difference_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X Y a b : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : ℝ) 1)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω)) S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω)) S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => Real.sign (X t ω - Y t ω) *
              (jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω))) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
        ∀ᵐ ω ∂P, ∀ T,
          |X T ω - Y T ω| - |X 0 ω - Y 0 ω| = I T ω +
            ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω - Y r.toNNReal ω) *
              (a r.toNNReal ω - b r.toNNReal ω) := by
  let Z := fun t ω => X t ω - Y t ω
  let D := fun t ω => a t ω - b t ω
  let K := fun t ω => jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω)
  let L := fun t ω => Real.sign (Z t ω) * K t ω
  have hLa : StronglyAdapted ℱ L := jacobi_signed_noise_adapted ℱ X Y hXa hYa
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) :=
    jacobi_signed_noise_paths_continuous P X Y hXc hYc
  have hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ ((2 : ℝ≥0) : ℝ) := by
    filter_upwards [hX, hY] with ω hx hy
    exact fun t => jacobi_signed_noise_bound _ _ (hx t) (hy t)
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind L hLa hLc 2 hLb
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact hx.sub hy
  have hD : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t := by
    filter_upwards [ha, hb] with ω haω hbω
    exact fun s t => (haω s t).sub (hbω s t)
  let J := fun T ω => |Z T ω| - |Z 0 ω| - ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (Z r.toNNReal ω) * D r.toNNReal ω
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [hZc, hD] with ω hz hd
    exact ((hz.abs.sub continuous_const).sub (timeIntegralPrimitive_continuous _
      (sign_drift_intervalIntegrable _ (fun t => D t ω) hz hd)))
  have heq (T : ℝ≥0) : I T =ᵐ[P] J T := by
    choose M hMa hMm hMc hM2 hMH hIto using fun n =>
      jacobi_smooth_difference_ito hB ℱ hBa hind X Y a b hXa hYa hXc hYc ha hb hX hY hXI hYI n
    choose H hH hM using fun n => hMH n T
    obtain ⟨G, hG, hIG⟩ := hIH T
    let Kn := fun n t ω => dyadicAbsoluteSlope n (Z t ω) * K t ω
    have hKb : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((2 : ℝ≥0) : ℝ) := by
      intro n
      filter_upwards [hX, hY] with ω hx hy
      intro t
      have hk : ‖K t ω‖ ≤ 2 := (norm_sub_le _ _).trans (by
        linarith [jacobiItoDiffusion_bound _ (hx t), jacobiItoDiffusion_bound _ (hy t)])
      have hs : ‖dyadicAbsoluteSlope n (Z t ω)‖ ≤ 1 := by
        simpa only [Real.norm_eq_abs] using dyadicAbsoluteSlope_abs_le_one n (Z t ω)
      change ‖dyadicAbsoluteSlope n (Z t ω) * K t ω‖ ≤ (2 : ℝ)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa only [one_mul] using hk)
    have hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => Kn n t ω) atTop (𝓝 (L t ω)) :=
      Eventually.of_forall fun ω t => (tendsto_dyadicAbsoluteSlope (Z t ω)).mul_const (K t ω)
    have hconv := ito_terminal_dominated_tendstoInMeasure hB.toIsPreBrownianReal ℱ hBa hind Kn L 2 T H G hH hG hKb hlim
    obtain ⟨ns, hns, hterm⟩ := hconv.exists_seq_tendsto_ae
    filter_upwards [hterm, ae_all_iff.mpr hM, ae_all_iff.mpr hIto, hIG, hXc, hYc, hX, hY, hD] with
      ω htermω hMω hItoω hIGω hXcω hYcω hXω hYω hDω
    have hz : Continuous (fun t => Z t ω) := hXcω.sub hYcω
    have hφ := ((tendsto_dyadicAbsolute (Z T ω)).sub (tendsto_dyadicAbsolute (Z 0 ω))).comp hns.tendsto_atTop
    have hd := (tendsto_dyadicSlope_drift_integral _ (fun t => D t ω) hz hDω T).comp hns.tendsto_atTop
    have hq : Tendsto (fun n => (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        dyadicAbsoluteCurvature (ns n) (Z r.toNNReal ω) * K r.toNNReal ω ^ 2) atTop (𝓝 0) := by
      simpa only [iteratedDeriv_two_dyadicAbsolute, Function.comp_def, Z, K] using
        (tendsto_jacobi_absolute_correction_integral _ _ hXcω hYcω hXω hYω T).comp hns.tendsto_atTop
    have hl := (hφ.sub hd).sub hq
    have hsame : ∀ n, (dyadicAbsolute (ns n) (Z T ω) - dyadicAbsolute (ns n) (Z 0 ω) -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), dyadicAbsoluteSlope (ns n) (Z r.toNNReal ω) * D r.toNNReal ω)) -
        (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
          dyadicAbsoluteCurvature (ns n) (Z r.toNNReal ω) * K r.toNNReal ω ^ 2) =
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind (H (ns n)) ω := by
      intro n
      have hi := (hItoω (ns n) T).1
      have hm := hMω (ns n)
      dsimp only [Z, D, K] at hi hm ⊢
      linarith only [hi, hm]
    have hl' := hl.congr' (Eventually.of_forall hsame)
    have hh := tendsto_nhds_unique htermω hl'
    change I T ω = |Z T ω| - |Z 0 ω| - _
    simpa only [sub_zero] using hIGω.trans hh
  have hmean (T : ℝ≥0) : (∫ ω, I T ω ∂P) = 0 := by
    obtain ⟨H, hH, hI⟩ := hIH 0
    have hzero := hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind L H hH)
    have hm := hIm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hzero).trans (integral_zero Ω ℝ))
  have hcommon := continuous_process_indistinguishable I J hIc hJc heq
  refine ⟨I, hIa, hIm, hIc, hI2, hIH, hmean, ?_⟩
  filter_upwards [hcommon] with ω hω
  intro T
  have h := hω T
  change I T ω = |Z T ω| - |Z 0 ω| - _ at h
  change |Z T ω| - |Z 0 ω| = I T ω + _
  linarith only [h]

end LaguerreGeneral.Internal
