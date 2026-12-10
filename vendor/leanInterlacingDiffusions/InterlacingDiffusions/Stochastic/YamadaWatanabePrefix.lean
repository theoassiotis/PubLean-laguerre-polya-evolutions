module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeGeneral
import Mathlib.Tactic

/-! Yamada–Watanabe comparison on a live prefix. The auxiliary processes have
actual Brownian semimartingale equations with supplied drift and noise. Only
on the live prefix must these equal the desired state coefficients. Thus no
global solution to the original SDER is assumed beyond the cutoff. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual continuous semimartingale extension of reflected prefix data.
The global equation uses independent supplied drift/noise; the desired SDER
coefficients, wall bounds and contacts are imposed ONLY through the cutoff.
This record contains no comparison, expectation or uniqueness assumption. -/
structure ReflectedPrefixSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (lower upper : Ω → C(ℝ≥0, ℝ)) (cutoff : Ω → ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  noise : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  lowerPush : Ω → StieltjesFunction ℝ≥0
  upperPush : Ω → StieltjesFunction ℝ≥0
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_lower : ∀ᵐ ω ∂P, Continuous (lowerPush ω)
  continuous_upper : ∀ᵐ ω ∂P, Continuous (upperPush ω)
  lower_zero : ∀ᵐ ω ∂P, lowerPush ω 0 = 0
  upper_zero : ∀ᵐ ω ∂P, upperPush ω 0 = 0
  regulator_adapted : StronglyAdapted ℱ (fun t ω => lowerPush ω t - upperPush ω t)
  lower_bound : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → lower ω t ≤ path t ω
  upper_bound : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → path t ω ≤ upper ω t
  lower_contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(lowerPush ω).measure.restrict (Iic (cutoff ω)),
    path t ω = lower ω t
  upper_contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(upperPush ω).measure.restrict (Iic (cutoff ω)),
    path t ω = upper ω t
  noise_adapted : StronglyAdapted ℱ noise
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => noise t ω)
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => drift r.toNNReal ω) volume s t
  noise_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → noise t ω = σ (path t ω)
  drift_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → drift t ω = b (path t ω)
  integral_equation : ∀ T,
    (fun ω => path T ω - path 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift r.toNNReal ω) -
      (lowerPush ω T - upperPush ω T)) =ᵐ[P]
        continuousLocalIto hB ℱ hBa hind noise noise_adapted noise_continuous T


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

  {cutoff : Ω → ℝ≥0}

local notation "PrefixSol" => ReflectedPrefixSolution P B hB ℱ hBa hind σ b lower upper cutoff

/-- Contact signs for two actual solution records and any continuous
sign-compatible gap test. No stochastic estimate is assumed. -/
theorem ReflectedPrefixSolution.regulator_sign (S R : PrefixSol) (φ : C(ℝ, ℝ))
    (hφneg : ∀ x, x ≤ 0 → φ x ≤ 0) (hφpos : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∀ᵐ ω ∂P, ∀ T, T ≤ cutoff ω →
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.lowerPush ω).measure) -
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.upperPush ω).measure) -
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.lowerPush ω).measure) +
      (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.upperPush ω).measure) ≤ 0 := by
  filter_upwards [S.lower_bound, S.upper_bound, S.lower_contact, S.upper_contact,
    R.lower_bound, R.upper_bound, R.lower_contact, R.upper_contact] with
    ω hSL hSU hSLc hSUc hRL hRU hRLc hRUc
  intro T hT
  have hsub : Icc (0 : ℝ≥0) T ⊆ Iic (cutoff ω) := fun t ht => ht.2.trans hT
  have hScL := ae_restrict_of_ae_restrict_of_subset hsub hSLc
  have hScU := ae_restrict_of_ae_restrict_of_subset hsub hSUc
  have hRcL := ae_restrict_of_ae_restrict_of_subset hsub hRLc
  have hRcU := ae_restrict_of_ae_restrict_of_subset hsub hRUc
  have h₁ : (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.lowerPush ω).measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hScL, ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact hφneg _ (by rw [ht]; exact sub_nonpos.mpr (hRL t (hsub hmem)))
  have h₂ : 0 ≤ (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(S.upperPush ω).measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [hScU, ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact hφpos _ (by rw [ht]; exact sub_nonneg.mpr (hRU t (hsub hmem)))
  have h₃ : 0 ≤ (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.lowerPush ω).measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [hRcL, ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact hφpos _ (by rw [ht]; exact sub_nonneg.mpr (hSL t (hsub hmem)))
  have h₄ : (∫ t in Icc 0 T, φ (S.path t ω - R.path t ω) ∂(R.upperPush ω).measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hRcU, ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact hφneg _ (by rw [ht]; exact sub_nonpos.mpr (hSU t (hsub hmem)))
  linarith

/-- Subtracting the two actual local solution equations uses the proved
canonical-local linearity, preserving the signed Stieltjes difference. -/
theorem ReflectedPrefixSolution.difference_integral_equation (S R : PrefixSol) :
    ∀ T, (fun ω => (S.path T ω - R.path T ω) - (S.path 0 ω - R.path 0 ω) -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), S.drift r.toNNReal ω - R.drift r.toNNReal ω) -
      ((S.lowerPush ω + R.upperPush ω) T - (S.upperPush ω + R.lowerPush ω) T)) =ᵐ[P]
        continuousLocalIto hB ℱ hBa hind (fun t ω => S.noise t ω - R.noise t ω)
          (fun t => (S.noise_adapted t).sub (R.noise_adapted t))
          (by filter_upwards [S.noise_continuous, R.noise_continuous] with ω hs hr; exact hs.sub hr) T := by
  have hsub := continuousLocalIto_sub (hB := hB) (hBa := hBa) (hind := hind) (fun t ω => S.noise t ω) (fun t ω => R.noise t ω)
    S.noise_adapted R.noise_adapted S.noise_continuous R.noise_continuous
  intro T
  filter_upwards [hsub, S.integral_equation T, R.integral_equation T,
    S.drift_integrable, R.drift_integrable] with ω hsubω hs hr hds hdr
  have hsi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hds 0 T)
  have hri := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hdr 0 T)
  rw [integral_sub hsi hri, hsubω T]
  change _ - ((S.lowerPush ω T + R.upperPush ω T) -
    (S.upperPush ω T + R.lowerPush ω T)) = _
  linarith only [hs, hr]

set_option backward.isDefEq.respectTransparency false in
/-- The smooth absolute-gap inequality is derived from the actual finite
variation Itô formula and the actual regulator sign. -/
theorem reflected_prefix_smooth_ito_bound (S R : PrefixSol) {D₀ : Set ℝ} (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → R.path t ω ∈ D₀) (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      CanonicalLocalItoSpec (hB := hB) (hBa := hBa) (hind := hind)
        (fun t ω => deriv (F.test n) (S.path t ω - R.path t ω) *
          (S.noise t ω - R.noise t ω)) I ∧
      ∀ᵐ ω ∂P, ∀ T, T ≤ cutoff ω →
        F.test n (S.path T ω - R.path T ω) - F.test n (S.path 0 ω - R.path 0 ω) ≤
          I T ω + (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            |S.path r.toNNReal ω - R.path r.toNNReal ω|) +
          (F.correction n : ℝ) * (T : ℝ) := by
  let Z := fun t ω => S.path t ω - R.path t ω
  let D := fun t ω => S.drift t ω - R.drift t ω
  let K := fun t ω => S.noise t ω - R.noise t ω
  let kL := fun ω => S.lowerPush ω + R.upperPush ω
  let kU := fun ω => S.upperPush ω + R.lowerPush ω
  have hZa : StronglyAdapted ℱ Z := fun t => (S.adapted t).sub (R.adapted t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact hs.sub hr
  have hD : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t := by
    filter_upwards [S.drift_integrable, R.drift_integrable] with ω hs hr
    exact fun s t => (hs s t).sub (hr s t)
  have hKa : StronglyAdapted ℱ K := fun t => (S.noise_adapted t).sub (R.noise_adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [S.noise_continuous, R.noise_continuous] with ω hs hr
    exact hs.sub hr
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
  obtain ⟨I, hIa, hIc, hIspec, hIto⟩ :=
    scalar_ito_C2_finiteVariation_continuous hB ℱ hBa hind Z D K hZa hZc hD hKa hKc
      kL kU hkLc hkUc hkL0 hkU0 hRa (S.difference_integral_equation R)
      (F.test n) (F.smooth n)
  have hφc : Continuous (deriv (F.test n)) := by
    simpa only [iteratedDeriv_one] using (F.smooth n).continuous_iteratedDeriv 1 (by norm_num)
  have hsign := S.regulator_sign R ⟨deriv (F.test n), hφc⟩ (F.slope_neg n) (F.slope_pos n)
  refine ⟨I, ⟨hIa, hIc, hIspec⟩, ?_⟩
  filter_upwards [hIto, hsign, S.continuous_path, R.continuous_path, hSD, hRD, S.noise_continuous, R.noise_continuous, hD, S.noise_prefix, R.noise_prefix, S.drift_prefix, R.drift_prefix] with ω hi hsg hs hr hsD hrD hσs hσr hDω hSN hRN hSB hRB
  intro T hT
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
    have hg := hsg T hT
    dsimp only [ContinuousMap.coe_mk] at hg
    change _ ≤ 0 at hg
    dsimp only [Z]
    linarith only [hg]
  have hdi : IntegrableOn (fun r : ℝ => deriv (F.test n) (Z r.toNNReal ω) * D r.toNNReal ω)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hDω 0 T).continuousOn_mul ((hfpath.comp continuous_real_toNNReal).continuousOn))
  have hgapi : IntegrableOn (fun r : ℝ => |Z r.toNNReal ω|) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hz.abs.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hdle : (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv (F.test n) (Z r.toNNReal ω) * D r.toNNReal ω) ≤
      (L : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), |Z r.toNNReal ω| := by
    rw [← integral_const_mul]
    apply integral_mono_ae hdi (hgapi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrmem
    have hrprefix : r.toNNReal ≤ cutoff ω := (Real.toNNReal_le_iff_le_coe.mpr hrmem.2).trans hT
    dsimp only [D]
    rw [hSB _ hrprefix, hRB _ hrprefix]
    calc
      _ ≤ |deriv (F.test n) (Z r.toNNReal ω) * (b (S.path r.toNNReal ω) - b (R.path r.toNNReal ω))| := le_abs_self _
      _ = |deriv (F.test n) (Z r.toNNReal ω)| * |(b (S.path r.toNNReal ω) - b (R.path r.toNNReal ω))| := abs_mul _ _
      _ ≤ 1 * ((L : ℝ) * |Z r.toNNReal ω|) :=
        mul_le_mul (F.slope_bound n _) (by simpa only [Real.dist_eq, Z] using (hb.dist_le_mul
          (S.path r.toNNReal ω) (hsD _ hrprefix) (R.path r.toNNReal ω) (hrD _ hrprefix))) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  let q := fun r : ℝ => iteratedDeriv 2 (F.test n) (Z r.toNNReal ω) * K r.toNNReal ω ^ 2
  have hqc : Continuous q :=
    ((((F.smooth n).continuous_iteratedDeriv' 2).comp hz).mul
      ((hσs.sub hσr).pow 2)).comp continuous_real_toNNReal
  have hqi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hqc.intervalIntegrable 0 T)
  have hqle : (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) ≤
      (F.correction n : ℝ) * (T : ℝ) := by
    rw [← integral_const_mul]
    have hv := integral_mono_ae (hqi.const_mul (1 / 2 : ℝ)) (integrable_const (F.correction n : ℝ)) (show
        ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), (1 / 2 : ℝ) * q r ≤ (F.correction n : ℝ) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrmem
      have hrprefix : r.toNNReal ≤ cutoff ω := (Real.toNNReal_le_iff_le_coe.mpr hrmem.2).trans hT
      dsimp only [q, K]
      rw [hSN _ hrprefix, hRN _ hrprefix]
      simpa only [Z, mul_assoc] using
        F.curvature_noise n (S.path r.toNNReal ω) (hsD _ hrprefix) (R.path r.toNNReal ω) (hrD _ hrprefix))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul] at hv
    simpa only [mul_comm] using hv
  have hit := hi T
  change F.test n (Z T ω) - F.test n (Z 0 ω) = I T ω + _ + _ + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) at hit
  change F.test n (Z T ω) - F.test n (Z 0 ω) ≤ _
  linarith only [hit, hreg, hdle, hqle]




/-- Earlier zero detection for a pointwise smaller sensor. -/
theorem yw_closed_exit_antitone_sensor (f g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hfg : ∀ t, f t ω ≤ g t ω) :
    boundedClosedExitTime f T ω ≤ boundedClosedExitTime g T ω := by
  apply le_csInf ⟨T, Or.inr (mem_singleton T)⟩
  intro t ht
  apply csInf_le ⟨0, fun _ _ => bot_le⟩
  rcases ht with ht | ht
  · exact Or.inl ⟨ht.1, (hfg t).trans ht.2⟩
  · exact Or.inr ht

/-- Actual gap/noise sensor, with no coefficient evaluation outside the prefix. -/
def ywPrefixGapSensor (S R : PrefixSol) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (n+1 : ℝ) - (|S.path t ω - R.path t ω| + |S.noise t ω - R.noise t ω|)

theorem ywPrefixGapSensor_adapted (S R : PrefixSol) (n : ℕ) :
    StronglyAdapted ℱ (ywPrefixGapSensor S R n) := fun t =>
  stronglyMeasurable_const.sub
    ((continuous_abs.comp_stronglyMeasurable ((S.adapted t).sub (R.adapted t))).add
      (continuous_abs.comp_stronglyMeasurable ((S.noise_adapted t).sub (R.noise_adapted t))))

theorem ywPrefixGapSensor_continuous (S R : PrefixSol) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => ywPrefixGapSensor S R n t ω) := by
  filter_upwards [S.continuous_path, R.continuous_path, S.noise_continuous, R.noise_continuous] with
    ω hs hr hσs hσr
  exact continuous_const.sub ((hs.sub hr).abs.add (hσs.sub hσr).abs)

/-- The gap/noise cap holds through the auxiliary exit. -/
theorem ywPrefixGapSensor_prefix_bounds (S R : PrefixSol)
    (h0 : S.path 0 =ᵐ[P] R.path 0) (n : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s, s ≤ boundedClosedExitTime (ywPrefixGapSensor S R n) T ω →
      |S.path s ω - R.path s ω| ≤ (n+1 : ℝ) ∧
      |S.noise s ω - R.noise s ω| ≤ (n+1 : ℝ) := by
  filter_upwards [ywPrefixGapSensor_continuous S R n, h0, S.noise_prefix, R.noise_prefix] with
    ω hc hz hSN hRN
  have hq0 : 0 ≤ ywPrefixGapSensor S R n 0 ω := by
    simp only [ywPrefixGapSensor, hSN 0 bot_le, hRN 0 bot_le, hz, sub_self,
      abs_zero, zero_add, sub_zero]
    positivity
  intro s hs
  have hq : 0 ≤ ywPrefixGapSensor S R n s ω := by
    by_cases hr : boundedClosedExitTime (ywPrefixGapSensor S R n) T ω = 0
    · have hs0 : s = 0 := le_antisymm (hr ▸ hs) bot_le
      simpa only [hs0] using hq0
    have hm : MapsTo (fun r => ywPrefixGapSensor S R n r ω)
        (Ico 0 (boundedClosedExitTime (ywPrefixGapSensor S R n) T ω)) (Ici 0) :=
      fun r hr => (boundedClosedExitTime_before _ T ω r hr.2).le
    apply hm.closure_left hc isClosed_Ici
    rw [closure_Ico (Ne.symm hr)]
    exact ⟨bot_le, hs⟩
  dsimp only [ywPrefixGapSensor] at hq
  constructor <;> linarith [abs_nonneg (S.path s ω - R.path s ω),
    abs_nonneg (S.noise s ω - R.noise s ω)]

/-- Intersect the actual live sensor and auxiliary amplitude sensor. -/
def ywPrefixSensor (q : ℝ≥0 → Ω → ℝ) (S R : PrefixSol) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => min (q t ω) (ywPrefixGapSensor S R n t ω)

theorem ywPrefixSensor_adapted (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (S R : PrefixSol) (n : ℕ) : StronglyAdapted ℱ (ywPrefixSensor q S R n) :=
  fun t => (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((hqa t).prodMk (ywPrefixGapSensor_adapted S R n t))

theorem ywPrefixSensor_continuous (q : ℝ≥0 → Ω → ℝ)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω)) (S R : PrefixSol) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => ywPrefixSensor q S R n t ω) := by
  filter_upwards [hqc, ywPrefixGapSensor_continuous S R n] with ω hq hg
  exact hq.min hg

theorem ywPrefixSensor_le_live (q : ℝ≥0 → Ω → ℝ) (S R : PrefixSol) (n : ℕ)
    (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (ywPrefixSensor q S R n) T ω ≤ boundedClosedExitTime q T ω :=
  yw_closed_exit_antitone_sensor _ _ T ω (fun _ => min_le_left _ _)

theorem ywPrefixSensor_le_gap (q : ℝ≥0 → Ω → ℝ) (S R : PrefixSol) (n : ℕ)
    (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (ywPrefixSensor q S R n) T ω ≤
      boundedClosedExitTime (ywPrefixGapSensor S R n) T ω :=
  yw_closed_exit_antitone_sensor _ _ T ω (fun _ => min_le_right _ _)

/-- On every finite continuous prefix a sufficiently large auxiliary cap has
no effect on the live cutoff. -/
theorem ywPrefixSensor_eventually_live (q : ℝ≥0 → Ω → ℝ) (S R : PrefixSol) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ n : ℕ,
      boundedClosedExitTime (ywPrefixSensor q S R n) T ω = boundedClosedExitTime q T ω := by
  filter_upwards [S.continuous_path, R.continuous_path, S.noise_continuous, R.noise_continuous] with
    ω hs hr hσs hσr
  have hgc := (hs.sub hr).abs.add (hσs.sub hσr).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hgc.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  have hpos (t : ℝ≥0) (ht : t ≤ T) : 0 < ywPrefixGapSensor S R n t ω := by
    have hc := hC t ⟨bot_le, ht⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hc
    dsimp only [ywPrefixGapSensor]
    simp only [Pi.add_apply, Pi.sub_apply] at hc
    linarith
  unfold boundedClosedExitTime
  congr 1
  ext t
  simp only [mem_union, mem_setOf_eq, ywPrefixSensor, min_le_iff]
  constructor
  · rintro (⟨ht, htq | htg⟩ | ht)
    · exact Or.inl ⟨ht, htq⟩
    · exact False.elim (not_le_of_gt (hpos t ht) htg)
    · exact Or.inr ht
  · rintro (⟨ht, htq⟩ | ht)
    · exact Or.inl ⟨ht, Or.inl htq⟩
    · exact Or.inr ht

end InterlacingDiffusions.Stochastic
