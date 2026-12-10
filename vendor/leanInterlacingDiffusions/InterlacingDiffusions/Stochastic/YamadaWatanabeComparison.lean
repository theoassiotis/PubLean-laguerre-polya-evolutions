module

public import InterlacingDiffusions.Stochastic.YamadaWatanabe
import Mathlib.Tactic

/-! Actual bounded reflected scalar comparison. The analytic test family is
explicit; its general-modulus construction and localization are separate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

local notation "Sol" => BoundedReflectedSolution P B hB ℱ hBa hind σ b lower upper

/-- Contact signs for two actual solution records and any continuous
sign-compatible gap test. No stochastic estimate is assumed. -/
theorem BoundedReflectedSolution.regulator_sign (S R : Sol) (φ : C(ℝ, ℝ))
    (hφneg : ∀ x, x ≤ 0 → φ x ≤ 0) (hφpos : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∀ᵐ ω ∂P, ∀ T,
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.lowerPush ω).measure) -
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.upperPush ω).measure) -
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.lowerPush ω).measure) +
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.upperPush ω).measure) ≤ 0 := by
  filter_upwards [S.lower_bound, S.upper_bound, S.lower_contact, S.upper_contact,
    R.lower_bound, R.upper_bound, R.lower_contact, R.upper_contact] with
    ω hSL hSU hSLc hSUc hRL hRU hRLc hRUc
  have hScL := (Reflection.ae_contact_of_noncontact_null _ _ _ hSL hSLc).mono
    (fun _ h => h.symm)
  have hScU := Reflection.ae_contact_of_noncontact_null _ _ _ hSU hSUc
  have hRcL := (Reflection.ae_contact_of_noncontact_null _ _ _ hRL hRLc).mono
    (fun _ h => h.symm)
  have hRcU := Reflection.ae_contact_of_noncontact_null _ _ _ hRU hRUc
  intro T
  have h₁ : (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.lowerPush ω).measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hScL] with t ht
    exact hφneg _ (by rw [ht]; exact sub_nonpos.mpr (hRL t))
  have h₂ : 0 ≤ (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.upperPush ω).measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hScU] with t ht
    exact hφpos _ (by rw [ht]; exact sub_nonneg.mpr (hRU t))
  have h₃ : 0 ≤ (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.lowerPush ω).measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hRcL] with t ht
    exact hφpos _ (by rw [ht]; exact sub_nonneg.mpr (hSL t))
  have h₄ : (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.upperPush ω).measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hRcU] with t ht
    exact hφneg _ (by rw [ht]; exact sub_nonpos.mpr (hSU t))
  linarith

/-- Actual terminal equations subtract for the same Brownian driver. The
positive and negative gap regulators are the sums of the appropriate pushes. -/
theorem BoundedReflectedSolution.difference_integral_equation (S R : Sol) :
    ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (S.path t ω) - σ (R.path t ω)) T ∧
      (fun ω => (S.path T ω - R.path T ω) - (S.path 0 ω - R.path 0 ω) -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (S.path r.toNNReal ω) - b (R.path r.toNNReal ω)) -
        ((S.lowerPush ω + R.upperPush ω) T - (S.upperPush ω + R.lowerPush ω) T)) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  intro T
  obtain ⟨H, hH, hS⟩ := S.integral_equation T
  obtain ⟨G, hG, hR⟩ := R.integral_equation T
  refine ⟨H - G, ?_, ?_⟩
  · have hsub := Lp.coeFn_sub H.val G.val
    filter_upwards [hsub, hH, hG] with z hz hHz hGz
    change (H.val - G.val) z = _
    rw [hz, Pi.sub_apply, hHz, hGz]
    simp only [horizonIntegrand, Set.indicator_sub]
  · rw [map_sub]
    have hsub := Lp.coeFn_sub (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
      (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G)
    filter_upwards [hsub, hS, hR, S.drift_integrable, R.drift_integrable] with
      ω hs hSω hRω haω hbω
    have hai := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (haω 0 T)
    have hbi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hbω 0 T)
    rw [hs, Pi.sub_apply, integral_sub hai hbi]
    change _ - ((S.lowerPush ω T + R.upperPush ω T) -
      (S.upperPush ω T + R.lowerPush ω T)) = _
    linarith only [hSω, hRω]

/-- Deterministic bound and continuity of the actual absolute gap. -/
theorem BoundedReflectedSolution.gap_bounded (S R : Sol) :
    ∀ᵐ ω ∂P, ∀ t, ‖|S.path t ω - R.path t ω|‖ ≤ ((S.pathBound + R.pathBound : ℝ≥0) : ℝ) := by
  filter_upwards [S.path_bounded, R.path_bounded] with ω hs hr
  intro t
  rw [Real.norm_eq_abs, abs_abs]
  exact (norm_sub_le _ _).trans (by simpa only [NNReal.coe_add] using add_le_add (hs t) (hr t))

theorem BoundedReflectedSolution.gap_integrable (S R : Sol) (t : ℝ≥0) :
    Integrable (fun ω => |S.path t ω - R.path t ω|) P := by
  apply (integrable_const ((S.pathBound + R.pathBound : ℝ≥0) : ℝ)).mono'
  · exact (continuous_abs.comp_stronglyMeasurable
      (((S.adapted t).mono (ℱ.le t)).sub ((R.adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  · exact (S.gap_bounded R).mono fun _ h => h t

set_option backward.isDefEq.respectTransparency false in
/-- The smooth absolute-gap inequality is derived from the actual finite
variation Itô formula and the actual regulator sign. -/
theorem bounded_reflected_smooth_ito_bound (S R : Sol) (F : YWTestFamily σ)
    (hσ : Continuous σ) (L : ℝ≥0) (hb : LipschitzWith L b) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, Martingale I ℱ P ∧
      (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
      ∀ᵐ ω ∂P, ∀ T,
        F.test n (S.path T ω - R.path T ω) - F.test n (S.path 0 ω - R.path 0 ω) ≤
          I T ω + (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            |S.path r.toNNReal ω - R.path r.toNNReal ω|) +
          (F.correction n : ℝ) * (T : ℝ) := by
  let Z := fun t ω => S.path t ω - R.path t ω
  let D := fun t ω => b (S.path t ω) - b (R.path t ω)
  let K := fun t ω => σ (S.path t ω) - σ (R.path t ω)
  let kL := fun ω => S.lowerPush ω + R.upperPush ω
  let kU := fun ω => S.upperPush ω + R.lowerPush ω
  have hZa : StronglyAdapted ℱ Z := fun t => (S.adapted t).sub (R.adapted t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact hs.sub hr
  have hD : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t := by
    filter_upwards [S.drift_integrable, R.drift_integrable] with ω hs hr
    exact fun s t => (hs s t).sub (hr s t)
  have hKa : StronglyAdapted ℱ K := fun t =>
    (hσ.comp_stronglyMeasurable (S.adapted t)).sub
      (hσ.comp_stronglyMeasurable (R.adapted t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact (hσ.comp hs).sub (hσ.comp hr)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ ((S.noiseBound + R.noiseBound : ℝ≥0) : ℝ) := by
    filter_upwards [S.noise_bounded, R.noise_bounded] with ω hs hr
    intro t
    exact (norm_sub_le _ _).trans (by simpa only [NNReal.coe_add] using add_le_add (hs t) (hr t))
  have hkLc : ∀ᵐ ω ∂P, Continuous (kL ω) := by
    filter_upwards [S.continuous_lower, R.continuous_upper] with ω hs hr
    exact hs.add hr
  have hkUc : ∀ᵐ ω ∂P, Continuous (kU ω) := by
    filter_upwards [S.continuous_upper, R.continuous_lower] with ω hs hr
    exact hs.add hr
  have hkL0 : ∀ᵐ ω ∂P, kL ω 0 = 0 := by
    filter_upwards [S.lower_zero, R.upper_zero] with ω hs hr
    change S.lowerPush ω 0 + R.upperPush ω 0 = 0
    rw [hs, hr, add_zero]
  have hkU0 : ∀ᵐ ω ∂P, kU ω 0 = 0 := by
    filter_upwards [S.upper_zero, R.lower_zero] with ω hs hr
    change S.upperPush ω 0 + R.lowerPush ω 0 = 0
    rw [hs, hr, add_zero]
  have hRa : StronglyAdapted ℱ (fun t ω => kL ω t - kU ω t) := by
    intro t
    convert (S.regulator_adapted t).sub (R.regulator_adapted t) using 1
    funext ω
    change (S.lowerPush ω t + R.upperPush ω t) - (S.upperPush ω t + R.lowerPush ω t) = _
    simp only [Pi.sub_apply]
    ring
  have h₁ : ∀ᵐ ω ∂P, ∀ t, ‖deriv (F.test n) (Z t ω)‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => by simpa only [Real.norm_eq_abs, NNReal.coe_one] using F.slope_bound n (Z t ω)
  have h₂ : ∀ᵐ ω ∂P, ∀ t, ‖iteratedDeriv 2 (F.test n) (Z t ω)‖ ≤ (F.curvature_bound n : ℝ) :=
    Eventually.of_forall fun ω t => F.curvature_norm n (Z t ω)
  obtain ⟨I, _hIa, hIm, _hIc, _hI2, hIH, hIto⟩ :=
    scalar_ito_C2_bounded_finiteVariation_continuous hB ℱ hBa hind Z D K hZa hZc hD hKa hKc
      (S.noiseBound + R.noiseBound) hKb kL kU hkLc hkUc hkL0 hkU0 hRa
      (S.difference_integral_equation R) (F.test n) (F.smooth n) 1 (F.curvature_bound n) h₁ h₂
  have hmean (T : ℝ≥0) : (∫ ω, I T ω ∂P) = 0 := by
    obtain ⟨H, hH, hI⟩ := hIH 0
    have hz := hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind
      (fun t ω => deriv (F.test n) (Z t ω) * K t ω) H hH)
    have hm := hIm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hz).trans (integral_zero Ω ℝ))
  have hφc : Continuous (deriv (F.test n)) := by
    simpa only [iteratedDeriv_one] using (F.smooth n).continuous_iteratedDeriv 1 (by norm_num)
  have hsign := S.regulator_sign R ⟨deriv (F.test n), hφc⟩ (F.slope_neg n) (F.slope_pos n)
  refine ⟨I, hIm, hmean, ?_⟩
  filter_upwards [hIto, hsign, S.continuous_path, R.continuous_path] with ω hi hsg hs hr
  intro T
  have hz : Continuous (fun t => Z t ω) := hs.sub hr
  have hfpath : Continuous (fun t => deriv (F.test n) (Z t ω)) := hφc.comp hz
  have hregint (k : StieltjesFunction ℝ≥0) :
      IntegrableOn (fun t => deriv (F.test n) (Z t ω)) (Icc 0 T) k.measure :=
    hfpath.continuousOn.integrableOn_compact isCompact_Icc
  have hsumL : (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(kL ω).measure) =
      (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(S.lowerPush ω).measure) +
      (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(R.upperPush ω).measure) := by
    rw [show (kL ω).measure = (S.lowerPush ω).measure + (R.upperPush ω).measure from
      StieltjesFunction.measure_add _ _, Measure.restrict_add,
      integral_add_measure (hregint _) (hregint _)]
  have hsumU : (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(kU ω).measure) =
      (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(S.upperPush ω).measure) +
      (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(R.lowerPush ω).measure) := by
    rw [show (kU ω).measure = (S.upperPush ω).measure + (R.lowerPush ω).measure from
      StieltjesFunction.measure_add _ _, Measure.restrict_add,
      integral_add_measure (hregint _) (hregint _)]
  have hreg : (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(kL ω).measure) -
      (∫ t in Icc 0 T, deriv (F.test n) (Z t ω) ∂(kU ω).measure) ≤ 0 := by
    rw [hsumL, hsumU]
    have hg := hsg T
    dsimp only [ContinuousMap.coe_mk] at hg
    change _ ≤ 0 at hg
    dsimp only [Z]
    linarith only [hg]
  have hDc : Continuous (fun t => D t ω) := (hb.continuous.comp hs).sub (hb.continuous.comp hr)
  have hdi : IntegrableOn (fun r : ℝ => deriv (F.test n) (Z r.toNNReal ω) * D r.toNNReal ω)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hfpath.mul hDc).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hgapi : IntegrableOn (fun r : ℝ => |Z r.toNNReal ω|) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hz.abs.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hdle : (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv (F.test n) (Z r.toNNReal ω) * D r.toNNReal ω) ≤
      (L : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), |Z r.toNNReal ω| := by
    rw [← integral_const_mul]
    apply integral_mono hdi (hgapi.const_mul _) fun r => ?_
    calc
      _ ≤ |deriv (F.test n) (Z r.toNNReal ω) * D r.toNNReal ω| := le_abs_self _
      _ = |deriv (F.test n) (Z r.toNNReal ω)| * |D r.toNNReal ω| := abs_mul _ _
      _ ≤ 1 * ((L : ℝ) * |Z r.toNNReal ω|) :=
        mul_le_mul (F.slope_bound n _) (by simpa only [Real.dist_eq, D, Z] using (hb.dist_le_mul
          (S.path r.toNNReal ω) (R.path r.toNNReal ω))) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  let q := fun r : ℝ => iteratedDeriv 2 (F.test n) (Z r.toNNReal ω) * K r.toNNReal ω ^ 2
  have hqc : Continuous q :=
    ((((F.smooth n).continuous_iteratedDeriv' 2).comp hz).mul
      (((hσ.comp hs).sub (hσ.comp hr)).pow 2)).comp continuous_real_toNNReal
  have hqi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hqc.intervalIntegrable 0 T)
  have hqle : (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) ≤
      (F.correction n : ℝ) * (T : ℝ) := by
    rw [← integral_const_mul]
    have hv := integral_mono (hqi.const_mul (1 / 2 : ℝ)) (integrable_const (F.correction n : ℝ))
      (fun r => by simpa only [q, Z, K, mul_assoc] using
        F.curvature_noise n (S.path r.toNNReal ω) (mem_univ _) (R.path r.toNNReal ω) (mem_univ _))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul] at hv
    simpa only [mul_comm] using hv
  have hit := hi T
  change F.test n (Z T ω) - F.test n (Z 0 ω) = I T ω + _ + _ + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) at hit
  change F.test n (Z T ω) - F.test n (Z 0 ω) ≤ _
  linarith only [hit, hreg, hdle, hqle]

theorem BoundedReflectedSolution.test_integrable (S R : Sol) (F : YWTestFamily σ)
    (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => F.test n (S.path t ω - R.path t ω)) P := by
  apply (integrable_const (((S.pathBound + R.pathBound : ℝ≥0) : ℝ) + (F.error n : ℝ))).mono'
  · exact ((F.smooth n).continuous.comp_stronglyMeasurable
      (((S.adapted t).mono (ℱ.le t)).sub ((R.adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  · filter_upwards [S.gap_bounded R] with ω hω
    have hgap := hω t
    rw [Real.norm_eq_abs, abs_abs] at hgap
    rw [Real.norm_eq_abs]
    have ha := F.approximate n (S.path t ω - R.path t ω)
    exact abs_le.mpr ⟨by linarith [abs_nonneg (S.path t ω - R.path t ω)],
      by linarith [(F.error n).coe_nonneg]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Expected smooth-gap comparison, proved from the actual signed Stieltjes
Itô identity. In particular, this expectation estimate is not a premise. -/
theorem bounded_reflected_smooth_comparison (S R : Sol) (F : YWTestFamily σ)
    (hσ : Continuous σ) (L : ℝ≥0) (hb : LipschitzWith L b) (n : ℕ) (T : ℝ≥0) :
    (∫ ω, F.test n (S.path T ω - R.path T ω) ∂P) ≤
      (∫ ω, F.test n (S.path 0 ω - R.path 0 ω) ∂P) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P) +
      (F.correction n : ℝ) * (T : ℝ) := by
  let G := fun t ω => |S.path t ω - R.path t ω|
  have hGm (t) : AEStronglyMeasurable (G t) P := (S.gap_integrable R t).aestronglyMeasurable
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact (hs.sub hr).abs
  have htime := bounded_process_time_expectation G hGm hGc (S.pathBound + R.pathBound)
    (S.gap_bounded R) T
  obtain ⟨I, hIm, hmean, hbound⟩ := bounded_reflected_smooth_ito_bound S R F hσ L hb n
  have h₀ := S.test_integrable R F n 0
  have hT := S.test_integrable R F n T
  have hI := hIm.integrable T
  have hD := htime.1.const_mul (L : ℝ)
  have hconst := integrable_const ((F.correction n : ℝ) * (T : ℝ)) (μ := P)
  have hpoint : ∀ᵐ ω ∂P, F.test n (S.path T ω - R.path T ω) ≤
      ((F.test n (S.path 0 ω - R.path 0 ω) + I T ω) +
        (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), G r.toNNReal ω)) +
      (F.correction n : ℝ) * (T : ℝ) := by
    filter_upwards [hbound] with ω hω
    have ht := hω T
    dsimp only [G]
    linarith only [ht]
  have hint := integral_mono_ae hT (((h₀.add hI).add hD).add hconst) hpoint
  simp only [Pi.add_apply] at hint
  have ho := integral_add ((h₀.add hI).add hD) hconst
  have hi := integral_add (h₀.add hI) hD
  have hj := integral_add h₀ hI
  simp only [Pi.add_apply] at ho hi hj
  rw [ho, hi, hj,
    hmean T, add_zero, integral_const_mul, htime.2] at hint
  simpa only [integral_const, probReal_univ, one_smul, G] using hint

/-- The absolute-gap Volterra inequality follows by sending the explicitly
constructed smooth errors to zero. -/
theorem bounded_reflected_l1_volterra (S R : Sol) (F : YWTestFamily σ)
    (hσ : Continuous σ) (L : ℝ≥0) (hb : LipschitzWith L b) (T : ℝ≥0) :
    (∫ ω, |S.path T ω - R.path T ω| ∂P) ≤
      (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P) := by
  let A := (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P)
  have hn (n : ℕ) : (∫ ω, |S.path T ω - R.path T ω| ∂P) ≤
      A + (F.correction n : ℝ) * (T : ℝ) + (F.error n : ℝ) := by
    have hc := bounded_reflected_smooth_comparison S R F hσ L hb n T
    have hleft := integral_mono (S.gap_integrable R T)
      ((S.test_integrable R F n T).add (integrable_const (F.error n : ℝ)))
      (fun ω => by
        simp only [Pi.add_apply]
        linarith [(F.approximate n (S.path T ω - R.path T ω)).1])
    have hright := integral_mono (S.test_integrable R F n 0) (S.gap_integrable R 0)
      (fun ω => (F.approximate n (S.path 0 ω - R.path 0 ω)).2)
    simp only [Pi.add_apply] at hleft
    rw [integral_add (S.test_integrable R F n T) (integrable_const _)] at hleft
    simp only [integral_const, probReal_univ, one_smul] at hleft
    dsimp only [A]
    linarith only [hleft, hright, hc]
  have hl : Tendsto (fun n => A + (F.correction n : ℝ) * (T : ℝ) + (F.error n : ℝ))
      atTop (𝓝 A) := by
    simpa only [zero_mul, add_zero] using
      ((tendsto_const_nhds.add (F.correction_tendsto.mul_const (T : ℝ))).add F.error_tendsto)
  exact ge_of_tendsto hl (Eventually.of_forall hn)

/-- L¹ comparison for bounded genuine reflected solutions with a supplied
analytic YW family. No localization or general-modulus family producer is
asserted by this intermediate theorem. -/
theorem bounded_reflected_l1_comparison (S R : Sol) (F : YWTestFamily σ)
    (hσ : Continuous σ) (L : ℝ≥0) (hb : LipschitzWith L b) (T : ℝ≥0) :
    (∫ ω, |S.path T ω - R.path T ω| ∂P) ≤
      (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) * Real.exp ((L : ℝ) * (T : ℝ)) := by
  let G := fun t ω => |S.path t ω - R.path t ω|
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact (hs.sub hr).abs
  have hEc := bounded_process_expectation_continuous G
    (fun t => (S.gap_integrable R t).aestronglyMeasurable) hGc
    (S.pathBound + R.pathBound) (S.gap_bounded R)
  let f : ℝ → ℝ := fun t => ∫ ω, G t.toNNReal ω ∂P
  have hfc : Continuous f := hEc.comp continuous_real_toNNReal
  have hn (t : ℝ) : 0 ≤ f t := integral_nonneg fun _ => abs_nonneg _
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
      f t ≤ f 0 + (L : ℝ) * ∫ s in (0 : ℝ)..t, f s := by
    have hv := bounded_reflected_l1_volterra S R F hσ L hb t.toNNReal
    simpa only [Real.toNNReal_zero, Real.coe_toNNReal t ht.1,
      intervalIntegral.integral_of_le ht.1, f, G] using hv
  have hgr := continuous_volterra_le_exp f hfc (f 0) L T (hn 0) L.coe_nonneg
    (fun t _ => hn t) hbound (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  simpa only [f, G, Real.toNNReal_coe, Real.toNNReal_zero] using hgr

/-- Common-initial-value bounded pathwise uniqueness for actual reflected
solutions with the same moving walls and Brownian driver. The analytic test
family remains an explicit named input until its producer is established. -/
theorem bounded_reflected_pathwise_unique (S R : Sol) (F : YWTestFamily σ)
    (hσ : Continuous σ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ T, S.path T ω = R.path T ω := by
  have hzero : (∫ ω, |S.path 0 ω - R.path 0 ω| ∂P) = 0 := by
    calc
      _ = ∫ _ω : Ω, (0 : ℝ) ∂P := integral_congr_ae (h0.mono fun ω h => by simp [h])
      _ = 0 := integral_zero Ω ℝ
  have heq (T : ℝ≥0) : S.path T =ᵐ[P] R.path T := by
    have hbnd := bounded_reflected_l1_comparison S R F hσ L hb T
    rw [hzero, zero_mul] at hbnd
    have hz : (∫ ω, |S.path T ω - R.path T ω| ∂P) = 0 :=
      le_antisymm hbnd (integral_nonneg fun _ => abs_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg (S.path T ω - R.path T ω))
      (S.gap_integrable R T)).mp hz
    exact hae.mono fun ω h => sub_eq_zero.mp (abs_eq_zero.mp h)
  exact continuous_process_indistinguishable S.path R.path S.continuous_path R.continuous_path heq

end InterlacingDiffusions.Stochastic
