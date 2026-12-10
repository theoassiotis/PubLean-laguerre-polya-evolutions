module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeComparison
import Mathlib.Tactic

/-! Actual bounded reflected scalar comparison for different approximating
noise coefficients and a common drift, Brownian driver and moving walls. The
original analytic test family may be restricted to the actual state domain.
The proof adapts the actual Ito/contact/expectation chain of the local
`YamadaWatanabeComparison` module; no difference estimate is a premise. -/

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
  {σ σ₁ σ₂ b : ℝ → ℝ} {D₀ : Set ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

local notation "Sol₁" => BoundedReflectedSolution P B hB ℱ hBa hind σ₁ b lower upper
local notation "Sol₂" => BoundedReflectedSolution P B hB ℱ hBa hind σ₂ b lower upper

/-- Literal Ito correction after uniformly approximating the original noise. -/
def approximateYWCorrection (F : YWTestFamilyOn σ D₀) (n : ℕ) (ε η : ℝ≥0) : ℝ≥0 :=
  2 * F.correction n + F.curvature_bound n * (ε + η)^2

/-- The original YW curvature control survives two independent coefficient
errors. This uses the absolute curvature cap, including negative curvature. -/
theorem approximateYW_curvature_noise (F : YWTestFamilyOn σ D₀) (n : ℕ) (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (x : ℝ) (hx : x ∈ D₀) (y : ℝ) (hy : y ∈ D₀) :
    (1 / 2 : ℝ) * iteratedDeriv 2 (F.test n) (x-y) * (σ₁ x-σ₂ y)^2 ≤
      (approximateYWCorrection F n ε η : ℝ) := by
  let c := iteratedDeriv 2 (F.test n) (x-y)
  let u := σ x - σ y
  let v := σ₁ x - σ₂ y
  let e : ℝ := ε + η
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have herr : |v-u| ≤ e := by
    calc
      _ = |(σ₁ x-σ x) - (σ₂ y-σ y)| := by congr 1; dsimp only [v,u]; ring
      _ ≤ |σ₁ x-σ x| + |σ₂ y-σ y| := abs_sub _ _
      _ ≤ e := add_le_add (by simpa only [Real.norm_eq_abs] using hε x hx)
        (by simpa only [Real.norm_eq_abs] using hη y hy)
  have hsquare : v^2 ≤ 2*u^2+2*e^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (v-u)) he).mpr herr
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (v-2*u)]
  have hcap : c ≤ (F.curvature_bound n : ℝ) :=
    (le_abs_self c).trans (by simpa only [Real.norm_eq_abs, c] using F.curvature_norm n (x-y))
  have horig := F.curvature_noise n x hx y hy
  change (1/2:ℝ)*c*u^2 ≤ (F.correction n : ℝ) at horig
  change (1/2:ℝ)*c*v^2 ≤ _
  simp only [approximateYWCorrection, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat]
  by_cases hc : 0 ≤ c
  · have hmul := mul_le_mul_of_nonneg_left hsquare hc
    have hcapmul := mul_le_mul_of_nonneg_right hcap (sq_nonneg e)
    change _ ≤ 2*(F.correction n : ℝ)+(F.curvature_bound n : ℝ)*e^2
    nlinarith only [hmul, hcapmul, horig]
  · have hneg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg v)
    have hnonneg : 0 ≤ 2*(F.correction n : ℝ)+(F.curvature_bound n : ℝ)*e^2 := by positivity
    change _ ≤ 2*(F.correction n : ℝ)+(F.curvature_bound n : ℝ)*e^2
    linarith

/-- Contact signs for two actual solution records and any continuous
sign-compatible gap test. No stochastic estimate is assumed. -/
theorem BoundedReflectedSolution.approximate_regulator_sign (S : Sol₁) (R : Sol₂) (φ : C(ℝ, ℝ))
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
theorem BoundedReflectedSolution.approximate_difference_integral_equation (S : Sol₁) (R : Sol₂) :
    ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ₁ (S.path t ω) - σ₂ (R.path t ω)) T ∧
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
theorem BoundedReflectedSolution.approximate_gap_bounded (S : Sol₁) (R : Sol₂) :
    ∀ᵐ ω ∂P, ∀ t, ‖|S.path t ω - R.path t ω|‖ ≤ ((S.pathBound + R.pathBound : ℝ≥0) : ℝ) := by
  filter_upwards [S.path_bounded, R.path_bounded] with ω hs hr
  intro t
  rw [Real.norm_eq_abs, abs_abs]
  exact (norm_sub_le _ _).trans (by simpa only [NNReal.coe_add] using add_le_add (hs t) (hr t))

theorem BoundedReflectedSolution.approximate_gap_integrable (S : Sol₁) (R : Sol₂) (t : ℝ≥0) :
    Integrable (fun ω => |S.path t ω - R.path t ω|) P := by
  apply (integrable_const ((S.pathBound + R.pathBound : ℝ≥0) : ℝ)).mono'
  · exact (continuous_abs.comp_stronglyMeasurable
      (((S.adapted t).mono (ℱ.le t)).sub ((R.adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  · exact (S.approximate_gap_bounded R).mono fun _ h => h t

set_option backward.isDefEq.respectTransparency false in
/-- The smooth absolute-gap inequality is derived from the actual finite
variation Itô formula and the actual regulator sign. -/
theorem approximate_reflected_smooth_ito_bound (S : Sol₁) (R : Sol₂) (F : YWTestFamilyOn σ D₀)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzWith L b) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, Martingale I ℱ P ∧
      (∀ T, (∫ ω, I T ω ∂P) = 0) ∧
      ∀ᵐ ω ∂P, ∀ T,
        F.test n (S.path T ω - R.path T ω) - F.test n (S.path 0 ω - R.path 0 ω) ≤
          I T ω + (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            |S.path r.toNNReal ω - R.path r.toNNReal ω|) +
          (approximateYWCorrection F n ε η : ℝ) * (T : ℝ) := by
  let Z := fun t ω => S.path t ω - R.path t ω
  let D := fun t ω => b (S.path t ω) - b (R.path t ω)
  let K := fun t ω => σ₁ (S.path t ω) - σ₂ (R.path t ω)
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
    (hσ₁.comp_stronglyMeasurable (S.adapted t)).sub
      (hσ₂.comp_stronglyMeasurable (R.adapted t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact (hσ₁.comp hs).sub (hσ₂.comp hr)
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
      (S.approximate_difference_integral_equation R) (F.test n) (F.smooth n) 1 (F.curvature_bound n) h₁ h₂
  have hmean (T : ℝ≥0) : (∫ ω, I T ω ∂P) = 0 := by
    obtain ⟨H, hH, hI⟩ := hIH 0
    have hz := hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind
      (fun t ω => deriv (F.test n) (Z t ω) * K t ω) H hH)
    have hm := hIm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hz).trans (integral_zero Ω ℝ))
  have hφc : Continuous (deriv (F.test n)) := by
    simpa only [iteratedDeriv_one] using (F.smooth n).continuous_iteratedDeriv 1 (by norm_num)
  have hsign := S.approximate_regulator_sign R ⟨deriv (F.test n), hφc⟩ (F.slope_neg n) (F.slope_pos n)
  refine ⟨I, hIm, hmean, ?_⟩
  filter_upwards [hIto, hsign, S.continuous_path, R.continuous_path, hSD, hRD] with ω hi hsg hs hr hsD hrD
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
      (((hσ₁.comp hs).sub (hσ₂.comp hr)).pow 2)).comp continuous_real_toNNReal
  have hqi : IntegrableOn q (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hqc.intervalIntegrable 0 T)
  have hqle : (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) ≤
      (approximateYWCorrection F n ε η : ℝ) * (T : ℝ) := by
    rw [← integral_const_mul]
    have hv := integral_mono (hqi.const_mul (1 / 2 : ℝ)) (integrable_const (approximateYWCorrection F n ε η : ℝ))
      (fun r => by simpa only [q, Z, K, mul_assoc] using
        approximateYW_curvature_noise F n ε η hε hη (S.path r.toNNReal ω) (hsD _) (R.path r.toNNReal ω) (hrD _))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul] at hv
    simpa only [mul_comm] using hv
  have hit := hi T
  change F.test n (Z T ω) - F.test n (Z 0 ω) = I T ω + _ + _ + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) at hit
  change F.test n (Z T ω) - F.test n (Z 0 ω) ≤ _
  linarith only [hit, hreg, hdle, hqle]

theorem BoundedReflectedSolution.approximate_test_integrable (S : Sol₁) (R : Sol₂) (F : YWTestFamilyOn σ D₀)
    (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => F.test n (S.path t ω - R.path t ω)) P := by
  apply (integrable_const (((S.pathBound + R.pathBound : ℝ≥0) : ℝ) + (F.error n : ℝ))).mono'
  · exact ((F.smooth n).continuous.comp_stronglyMeasurable
      (((S.adapted t).mono (ℱ.le t)).sub ((R.adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  · filter_upwards [S.approximate_gap_bounded R] with ω hω
    have hgap := hω t
    rw [Real.norm_eq_abs, abs_abs] at hgap
    rw [Real.norm_eq_abs]
    have ha := F.approximate n (S.path t ω - R.path t ω)
    exact abs_le.mpr ⟨by linarith [abs_nonneg (S.path t ω - R.path t ω)],
      by linarith [(F.error n).coe_nonneg]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Expected smooth-gap comparison, proved from the actual signed Stieltjes
Itô identity. In particular, this expectation estimate is not a premise. -/
theorem approximate_reflected_smooth_comparison (S : Sol₁) (R : Sol₂) (F : YWTestFamilyOn σ D₀)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (ε η : ℝ≥0)
    (hε : ∀ x ∈ D₀, ‖σ₁ x - σ x‖ ≤ (ε : ℝ))
    (hη : ∀ x ∈ D₀, ‖σ₂ x - σ x‖ ≤ (η : ℝ))
    (L : ℝ≥0) (hb : LipschitzWith L b) (n : ℕ) (T : ℝ≥0) :
    (∫ ω, F.test n (S.path T ω - R.path T ω) ∂P) ≤
      (∫ ω, F.test n (S.path 0 ω - R.path 0 ω) ∂P) +
      (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, |S.path r.toNNReal ω - R.path r.toNNReal ω| ∂P) +
      (approximateYWCorrection F n ε η : ℝ) * (T : ℝ) := by
  let G := fun t ω => |S.path t ω - R.path t ω|
  have hGm (t) : AEStronglyMeasurable (G t) P := (S.approximate_gap_integrable R t).aestronglyMeasurable
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact (hs.sub hr).abs
  have htime := bounded_process_time_expectation G hGm hGc (S.pathBound + R.pathBound)
    (S.approximate_gap_bounded R) T
  obtain ⟨I, hIm, hmean, hbound⟩ := approximate_reflected_smooth_ito_bound S R F hσ₁ hσ₂ hSD hRD ε η hε hη L hb n
  have h₀ := S.approximate_test_integrable R F n 0
  have hT := S.approximate_test_integrable R F n T
  have hI := hIm.integrable T
  have hD := htime.1.const_mul (L : ℝ)
  have hconst := integrable_const ((approximateYWCorrection F n ε η : ℝ) * (T : ℝ)) (μ := P)
  have hpoint : ∀ᵐ ω ∂P, F.test n (S.path T ω - R.path T ω) ≤
      ((F.test n (S.path 0 ω - R.path 0 ω) + I T ω) +
        (L : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), G r.toNNReal ω)) +
      (approximateYWCorrection F n ε η : ℝ) * (T : ℝ) := by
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


end InterlacingDiffusions.Stochastic
