module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallPicardLaw
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto

/-! Stochastic Yamada–Watanabe initial-state stability for actual scalar
prefixes on a fixed compact reflecting interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0}

/-- A compact Lipschitz coefficient has a linear Yamada–Watanabe
modulus on its actual state domain. -/
theorem fixedWall_noise_linearModulus (hlu : l ≤ u) (Lσ : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) :
    ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      (σ x - σ y)^2 ≤ (((Lσ^2*(u-l).toNNReal : ℝ≥0) : ℝ)) * |x-y| := by
  intro x hx y hy
  have hdist := hσ.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq] at hdist
  have hs : (σ x - σ y)^2 ≤ (Lσ : ℝ)^2 * |x-y|^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdist 2
  have hb : |x-y| ≤ u-l := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have h := mul_le_mul_of_nonneg_right hb (abs_nonneg (x-y))
  rw [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ (sub_nonneg.mpr hlu)]
  apply hs.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_two] using h) (sq_nonneg _)

/-- Actual one-basis fixed-wall prefixes with possibly different initial
states satisfy the deterministic-time L¹ stability estimate. -/
theorem fixedWallPrefix_l1Stability
    (S R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T))
    (hlu : l ≤ u) (Lσ Lb C : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (hσb : ∀ z ∈ Icc l u, ‖σ z‖ ≤ (C : ℝ)) (t : ℝ≥0) (ht : t ≤ T) :
    (∫ ω, |S.path t ω - R.path t ω| ∂P) ≤
      (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) * Real.exp ((Lb : ℝ) * (t : ℝ)) := by
  let X := S.toPrefixSolution
  let Y := R.toPrefixSolution
  let G := fun s ω => |X.path (min s T) ω - Y.path (min s T) ω|
  let E := fun s => ∫ ω, G s ω ∂P
  let F := scalarLinearYWModulus.testFamilyOn σ (Icc l u) (Lσ^2*(u-l).toNNReal)
    (fun x hx y hy _ => fixedWall_noise_linearModulus hlu Lσ hσ x hx y hy)
  have hSD : ∀ᵐ ω ∂P, ∀ s, s ≤ T → X.path s ω ∈ Icc l u := by
    filter_upwards [X.lower_bound,X.upper_bound] with ω hL hU s hs
    exact ⟨hL s hs,hU s hs⟩
  have hRD : ∀ᵐ ω ∂P, ∀ s, s ≤ T → Y.path s ω ∈ Icc l u := by
    filter_upwards [Y.lower_bound,Y.upper_bound] with ω hL hU s hs
    exact ⟨hL s hs,hU s hs⟩
  have hGm (s : ℝ≥0) : AEStronglyMeasurable (G s) P :=
    (continuous_abs.comp_stronglyMeasurable
      (((X.adapted (min s T)).sub (Y.adapted (min s T))).mono (ℱ.le (min s T)))).aestronglyMeasurable
  have hGc : ∀ᵐ ω ∂P, Continuous (fun s => G s ω) := by
    filter_upwards [X.continuous_path,Y.continuous_path] with ω hX hY
    exact ((hX.sub hY).comp (continuous_id.min continuous_const)).abs
  have hGb : ∀ᵐ ω ∂P, ∀ s, ‖G s ω‖ ≤ ((u-l).toNNReal : ℝ) := by
    filter_upwards [hSD,hRD] with ω hX hY s
    have hx := hX (min s T) (min_le_right _ _)
    have hy := hY (min s T) (min_le_right _ _)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hlu)]
    change ‖|X.path (min s T) ω - Y.path (min s T) ω|‖ ≤ u-l
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hGi (s : ℝ≥0) : Integrable (G s) P :=
    (integrable_const _).mono' (hGm s) (hGb.mono fun _ h => h s)
  have hEc : Continuous E := bounded_process_expectation_continuous G hGm hGc (u-l).toNNReal hGb
  have hTime s := bounded_process_time_expectation G hGm hGc (u-l).toNNReal hGb s
  have hE0 s : 0 ≤ E s := integral_nonneg fun _ => abs_nonneg _
  have hVolErr (m : ℕ) (s : ℝ≥0) (hs : s ≤ T) :
      E s ≤ E 0 + (Lb : ℝ)*(∫ r in Ioc (0 : ℝ) (s : ℝ), E r.toNNReal) +
        (F.correction m : ℝ)*(s : ℝ) + 2*(F.error m : ℝ) := by
    obtain ⟨J,hJspec,hPath⟩ := reflected_prefix_smooth_ito_bound X Y F hSD hRD Lb hb m
    let W := fun s ω => deriv (F.test m) (X.path s ω-Y.path s ω)*(X.noise s ω - Y.noise s ω)
    have hφc : Continuous (deriv (F.test m)) := by
      simpa only [iteratedDeriv_one] using (F.smooth m).continuous_iteratedDeriv 1 (by norm_num)
    have hWa : StronglyAdapted ℱ W := fun r =>
      (hφc.comp_stronglyMeasurable ((X.adapted r).sub (Y.adapted r))).mul
        ((X.noise_adapted r).sub (Y.noise_adapted r))
    have hWc : ∀ᵐ ω ∂P, Continuous (fun r => W r ω) := by
      filter_upwards [X.continuous_path,Y.continuous_path,X.noise_continuous,Y.noise_continuous]
        with ω hx hy hk hl
      exact (hφc.comp (hx.sub hy)).mul (hk.sub hl)
    have hWb : ∀ᵐ ω ∂P, ∀ r ≤ s, ‖W r ω‖ ≤ ((C+C : ℝ≥0) : ℝ) := by
      filter_upwards [hSD,hRD,X.noise_prefix,Y.noise_prefix] with ω hX hY hk hl r hr
      have hrt := hr.trans hs
      have h1 := (norm_sub_le (σ (X.path r ω)) (σ (Y.path r ω))).trans
        (add_le_add (hσb _ (hX r hrt)) (hσb _ (hY r hrt)))
      change ‖deriv (F.test m) (X.path r ω-Y.path r ω)*(X.noise r ω-Y.noise r ω)‖ ≤ _
      rw [norm_mul,hk r hrt,hl r hrt,Real.norm_eq_abs,NNReal.coe_add]
      exact (mul_le_mul (F.slope_bound m _) h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmean := canonicalLocalItoSpec_bounded_stopping_mean hB ℱ hBa hind W hWa hWc
      J hJspec (fun _ => s) (isStoppingTime_const ℱ s) s (fun _ => le_rfl) (C+C) hWb
    let V := fun ω => ∫ r in Ioc (0 : ℝ) (s : ℝ), G r.toNNReal ω
    have hVi : Integrable V P := (hTime s).1
    let A := (F.correction m : ℝ)*(s : ℝ)+2*(F.error m : ℝ)
    have hpoint : ∀ᵐ ω ∂P, G s ω ≤ G 0 ω + J s ω + (Lb : ℝ)*V ω + A := by
      filter_upwards [hPath] with ω hω
      have h := hω s hs
      have hd : (∫ r in Ioc (0 : ℝ) (s : ℝ), |X.path r.toNNReal ω-Y.path r.toNNReal ω|) = V ω := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        simp only [G,min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs)]
      rw [hd] at h
      have h0 := (F.approximate m (X.path 0 ω-Y.path 0 ω)).2
      have hT := (F.approximate m (X.path s ω-Y.path s ω)).1
      have he0 : G 0 ω = |X.path 0 ω-Y.path 0 ω| := by simp only [G,zero_min]
      have hes : G s ω = |X.path s ω-Y.path s ω| := by simp only [G,min_eq_left hs]
      rw [he0,hes]
      dsimp only [A]
      linarith only [h,h0,hT,(F.error m).coe_nonneg]
    have hI := integral_mono_ae (hGi s)
      ((((hGi 0).add hmean.1).add (hVi.const_mul (Lb : ℝ))).add (integrable_const A)) hpoint
    have hA3 := integral_add (((hGi 0).add hmean.1).add (hVi.const_mul (Lb : ℝ))) (integrable_const A)
    have hA2 := integral_add ((hGi 0).add hmean.1) (hVi.const_mul (Lb : ℝ))
    have hA1 := integral_add (hGi 0) hmean.1
    simp only [Pi.add_apply] at hI hA3 hA2 hA1
    rw [hA3,hA2,hA1,hmean.2,integral_const_mul,(hTime s).2,integral_const] at hI
    simp only [add_zero,probReal_univ,one_smul] at hI
    change E s ≤ E 0 + (Lb : ℝ)*(∫ r in Ioc (0 : ℝ) (s : ℝ), E r.toNNReal) + A at hI
    dsimp only [A] at hI
    linarith only [hI]
  have hVol (s : ℝ≥0) (hs : s ≤ T) :
      E s ≤ E 0 + (Lb : ℝ)*(∫ r in Ioc (0 : ℝ) (s : ℝ), E r.toNNReal) := by
    have hlim : Tendsto (fun m => E 0 + (Lb : ℝ)*(∫ r in Ioc (0 : ℝ) (s : ℝ), E r.toNNReal) +
        (F.correction m : ℝ)*(s : ℝ) + 2*(F.error m : ℝ)) atTop
      (𝓝 (E 0 + (Lb : ℝ)*(∫ r in Ioc (0 : ℝ) (s : ℝ), E r.toNNReal))) := by
      simpa only [zero_mul,mul_zero,add_zero] using
        ((tendsto_const_nhds.add (F.correction_tendsto.mul_const (s : ℝ))).add
          (F.error_tendsto.const_mul 2))
    exact ge_of_tendsto hlim (Eventually.of_forall fun m => hVolErr m s hs)
  have hgr := continuous_volterra_le_exp (fun r => E r.toNNReal) (hEc.comp continuous_real_toNNReal)
    (E 0) Lb T (hE0 0) Lb.coe_nonneg (fun r _ => hE0 r.toNNReal)
    (by
      intro r hr
      have he := hVol r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      simpa only [Real.coe_toNNReal _ hr.1,intervalIntegral.integral_of_le hr.1] using he)
    (t : ℝ) ⟨t.coe_nonneg,ht⟩
  have hGap (s : ℝ≥0) (hs : s ≤ T) : E s = ∫ ω, |S.path s ω-R.path s ω| ∂P := by
    apply integral_congr_ae
    filter_upwards [S.auxiliaryPath_prefix,R.auxiliaryPath_prefix] with ω hS hR
    change |S.auxiliaryPath (min s T) ω-R.auxiliaryPath (min s T) ω| = _
    rw [min_eq_left hs,hS s hs,hR s hs]
  simpa only [Real.toNNReal_coe,hGap t ht,hGap 0 bot_le] using hgr

/-- L¹ convergence of initially measurable starting values gives convergence
in measure of the actual capped fixed-wall paths at each observation time. -/
theorem fixedWallPrefix_tendstoInMeasure_of_initial
    (X : ℕ → ReflectedPrefixEquation P B hB ℱ hBa hind σ b
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T))
    (Y : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T))
    (hlu : l ≤ u) (Lσ Lb C : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (hσb : ∀ z ∈ Icc l u, ‖σ z‖ ≤ (C : ℝ))
    (h0 : Tendsto (fun n => ∫ ω, |(X n).path 0 ω - Y.path 0 ω| ∂P) atTop (𝓝 0))
    (t : ℝ≥0) : TendstoInMeasure P (fun n => (X n).path (min t T)) atTop (Y.path (min t T)) := by
  let s := min t T
  let D := fun n ω => (X n).path s ω-Y.path s ω
  have hs : s ≤ T := min_le_right t T
  have hD (n : ℕ) : ∀ᵐ ω ∂P, ‖D n ω‖ ≤ u-l := by
    filter_upwards [(X n).lower_bound,(X n).upper_bound,Y.lower_bound,Y.upper_bound]
      with ω hXl hXu hYl hYu
    have hx1 : l ≤ (X n).path s ω := hXl s hs
    have hx2 : (X n).path s ω ≤ u := hXu s hs
    have hy1 : l ≤ Y.path s ω := hYl s hs
    have hy2 : Y.path s ω ≤ u := hYu s hs
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp only [D]; linarith only [hx1,hy2],
      by dsimp only [D]; linarith only [hx2,hy1]⟩
  have hD2 n : MemLp (D n) 2 P := MemLp.of_bound
    ((((X n).adapted s).sub (Y.adapted s)).mono (ℱ.le s)).aestronglyMeasurable (u-l) (hD n)
  apply real_tendstoInMeasure_of_mean_square_tendsto _ _ hD2
  have hbnd (n : ℕ) : (∫ ω, (D n ω)^2 ∂P) ≤
      (u-l)*((∫ ω, |(X n).path 0 ω-Y.path 0 ω| ∂P)*Real.exp ((Lb : ℝ)*(s : ℝ))) := by
    have hd : (∫ ω, (D n ω)^2 ∂P) ≤ (u-l)*∫ ω, |D n ω| ∂P := by
      rw [← integral_const_mul]
      have hI := ((hD2 n).norm.integrable (by norm_num)).const_mul (u-l)
      simp only [Real.norm_eq_abs] at hI
      apply integral_mono_ae (hD2 n).integrable_sq hI
      filter_upwards [hD n] with ω hω
      rw [Real.norm_eq_abs] at hω
      simpa only [← sq_abs (D n ω),pow_two] using mul_le_mul_of_nonneg_right hω (abs_nonneg _)
    exact hd.trans (mul_le_mul_of_nonneg_left
      (fixedWallPrefix_l1Stability (X n) Y hlu Lσ Lb C hσ hb hσb s hs) (sub_nonneg.mpr hlu))
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbnd ?_
  simpa only [mul_zero,zero_mul] using
    (h0.mul_const (Real.exp ((Lb : ℝ)*(s : ℝ)))).const_mul (u-l)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
