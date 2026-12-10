module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeComparison
public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationLocal
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
import Mathlib.Tactic

/-! Unbounded actual reflected solution data and localization for the YW
comparison. All local stochastic terms are actual canonical local integrals.
No stopped-integrand continuity or global martingale is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A genuine scalar reflected solution expressed using the actual continuous
local Brownian integral. No deterministic bounds, moments or expectation
estimates are required. The coefficient noise is continuous and adapted. -/
structure ReflectedSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (lower upper : Ω → C(ℝ≥0, ℝ)) where
  path : ℝ≥0 → Ω → ℝ
  lowerPush : Ω → StieltjesFunction ℝ≥0
  upperPush : Ω → StieltjesFunction ℝ≥0
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_lower : ∀ᵐ ω ∂P, Continuous (lowerPush ω)
  continuous_upper : ∀ᵐ ω ∂P, Continuous (upperPush ω)
  lower_zero : ∀ᵐ ω ∂P, lowerPush ω 0 = 0
  upper_zero : ∀ᵐ ω ∂P, upperPush ω 0 = 0
  regulator_adapted : StronglyAdapted ℱ (fun t ω => lowerPush ω t - upperPush ω t)
  lower_bound : ∀ᵐ ω ∂P, ∀ t, lower ω t ≤ path t ω
  upper_bound : ∀ᵐ ω ∂P, ∀ t, path t ω ≤ upper ω t
  lower_contact : ∀ᵐ ω ∂P, (lowerPush ω).measure {t | lower ω t < path t ω} = 0
  upper_contact : ∀ᵐ ω ∂P, (upperPush ω).measure {t | path t ω < upper ω t} = 0
  noise_adapted : StronglyAdapted ℱ (fun t ω => σ (path t ω))
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => σ (path t ω))
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => b (path r.toNNReal ω)) volume s t
  integral_equation : ∀ T,
    (fun ω => path T ω - path 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (path r.toNNReal ω)) -
      (lowerPush ω T - upperPush ω T)) =ᵐ[P]
        continuousLocalIto hB ℱ hBa hind (fun t ω => σ (path t ω))
          noise_adapted noise_continuous T

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

set_option backward.isDefEq.respectTransparency false in
/-- Linearity of actual canonical continuous local integrals, proved through
bounded clipped martingales on every finite continuous prefix. -/
theorem continuousLocalIto_sub (K L : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB ℱ hBa hind (fun t ω => K t ω - L t ω)
        (fun t => (hKa t).sub (hLa t))
        (by filter_upwards [hKc, hLc] with ω hk hl; exact hk.sub hl) T ω =
      continuousLocalIto hB ℱ hBa hind K hKa hKc T ω -
      continuousLocalIto hB ℱ hBa hind L hLa hLc T ω := by
  let Kn := fun n t ω => realAmplitudeClip n (K t ω)
  let Ln := fun n t ω => realAmplitudeClip n (L t ω)
  have hKna (n) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hLna (n) : StronglyAdapted ℱ (Ln n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hLa t)
  have hKnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hLnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n t ω) :=
    hLc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hKnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => realAmplitudeClip_bound _ _
  have hLnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Ln n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => realAmplitudeClip_bound _ _
  choose I hIa _hIm hIc _hI2 hIH using fun n =>
    exists_global_bounded_ito_terminal hB ℱ hBa hind (Kn n) (hKna n) (hKnc n) n (hKnb n)
  choose J hJa _hJm hJc _hJ2 hJH using fun n =>
    exists_global_bounded_ito_terminal hB ℱ hBa hind (Ln n) (hLna n) (hLnc n) n (hLnb n)
  have hNI (n : ℕ) (T : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => Kn n t ω - Ln n t ω) T ∧
      (fun ω => I n T ω - J n T ω) =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H, hH, hi⟩ := hIH n T
    obtain ⟨G, hG, hj⟩ := hJH n T
    refine ⟨H - G, ?_, ?_⟩
    · have hs := Lp.coeFn_sub H.val G.val
      filter_upwards [hs, hH, hG] with z hz hHz hGz
      change (H.val - G.val) z = _
      rw [hz, Pi.sub_apply, hHz, hGz]
      simp only [horizonIntegrand, Set.indicator_sub]
    · rw [map_sub]
      have hs := Lp.coeFn_sub (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
        (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G)
      filter_upwards [hs, hi, hj] with ω hsω hiω hjω
      rw [hsω, Pi.sub_apply, hiω, hjω]
  have hNa (n) : StronglyAdapted ℱ (fun t ω => Kn n t ω - Ln n t ω) :=
    fun t => (hKna n t).sub (hLna n t)
  have hNc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω - Ln n t ω) := by
    filter_upwards [hKnc n, hLnc n] with ω hk hl
    exact hk.sub hl
  have hNb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω - Ln n t ω‖ ≤ ((n + n : ℝ≥0) : ℝ) := by
    filter_upwards [hKnb n, hLnb n] with ω hk hl t
    exact (norm_sub_le _ _).trans (by simpa only [NNReal.coe_add] using add_le_add (hk t) (hl t))
  have hMNc (n) : ∀ᵐ ω ∂P, Continuous (fun t => I n t ω - J n t ω) := by
    filter_upwards [hIc n, hJc n] with ω hi hj
    exact hi.sub hj
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω - L t ω) := by
    filter_upwards [hKc, hLc] with ω hk hl
    exact hk.sub hl
  have hKI (n) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    (Kn n) (hKna n) (hKnc n) n (hKnb n) (I n) (hIc n) (hIH n)
  have hLJ (n) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind L hLa hLc
    (Ln n) (hLna n) (hLnc n) n (hLnb n) (J n) (hJc n) (hJH n)
  have hDN (n) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    (fun t ω => K t ω - L t ω) (fun t => (hKa t).sub (hLa t)) hDc
    (fun t ω => Kn n t ω - Ln n t ω) (hNa n) (hNc n) (n+n) (hNb n)
    (fun t ω => I n t ω - J n t ω) (hMNc n) (hNI n)
  filter_upwards [hKc, hLc, ae_all_iff.mpr hKI, ae_all_iff.mpr hLJ, ae_all_iff.mpr hDN] with
    ω hk hl hki hlj hdn
  intro T
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hl.continuousOn
  let n : ℕ := ⌈max C D⌉₊
  have hke (s : ℝ≥0) (hs : s ≤ T) : K s ω = Kn n s ω := by
    exact (realAmplitudeClip_eq_of_bound n _ ((hC s ⟨bot_le, hs⟩).trans
      ((le_max_left C D).trans (Nat.le_ceil _)))).symm
  have hle (s : ℝ≥0) (hs : s ≤ T) : L s ω = Ln n s ω := by
    exact (realAmplitudeClip_eq_of_bound n _ ((hD s ⟨bot_le, hs⟩).trans
      ((le_max_right C D).trans (Nat.le_ceil _)))).symm
  have hde : ∀ s ≤ T, K s ω - L s ω = Kn n s ω - Ln n s ω :=
    fun s hs => by rw [hke s hs, hle s hs]
  exact (hdn n T hde T le_rfl).trans (by rw [hki n T hke T le_rfl, hlj n T hle T le_rfl])

local notation "LocalSol" => ReflectedSolution P B hB ℱ hBa hind σ b lower upper

/-- Contact signs for two actual solution records and any continuous
sign-compatible gap test. No stochastic estimate is assumed. -/
theorem ReflectedSolution.regulator_sign (S R : LocalSol) (φ : C(ℝ, ℝ))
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

/-- Subtracting the two actual local solution equations uses the proved
canonical-local linearity, preserving the signed Stieltjes difference. -/
theorem ReflectedSolution.difference_integral_equation (S R : LocalSol) :
    ∀ T, (fun ω => (S.path T ω - R.path T ω) - (S.path 0 ω - R.path 0 ω) -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (S.path r.toNNReal ω) - b (R.path r.toNNReal ω)) -
      ((S.lowerPush ω + R.upperPush ω) T - (S.upperPush ω + R.lowerPush ω) T)) =ᵐ[P]
        continuousLocalIto hB ℱ hBa hind (fun t ω => σ (S.path t ω) - σ (R.path t ω))
          (fun t => (S.noise_adapted t).sub (R.noise_adapted t))
          (by filter_upwards [S.noise_continuous, R.noise_continuous] with ω hs hr; exact hs.sub hr) T := by
  have hsub := continuousLocalIto_sub (hB := hB) (hBa := hBa) (hind := hind) (fun t ω => σ (S.path t ω)) (fun t ω => σ (R.path t ω))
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

/-- The exact clipped true-L² family specification already returned by the
actual local Itô formula. This is notation for that full characterization. -/
def CanonicalLocalItoSpec (K J : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
    ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, StronglyAdapted ℱ (G n) ∧ Martingale (G n) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => G n t ω)) ∧ (∀ t, MemLp (G n t) 2 P) ∧
          ∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
                G n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
        ∀ t ≤ T, J t ω = G n t ω

set_option backward.isDefEq.respectTransparency false in
/-- The smooth absolute-gap inequality is derived from the actual finite
variation Itô formula and the actual regulator sign. -/
theorem reflected_smooth_ito_bound (S R : LocalSol) {D₀ : Set ℝ} (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀) (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      CanonicalLocalItoSpec (hB := hB) (hBa := hBa) (hind := hind)
        (fun t ω => deriv (F.test n) (S.path t ω - R.path t ω) *
          (σ (S.path t ω) - σ (R.path t ω))) I ∧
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
  filter_upwards [hIto, hsign, S.continuous_path, R.continuous_path, hSD, hRD, S.noise_continuous, R.noise_continuous, hD] with ω hi hsg hs hr hsD hrD hσs hσr hDω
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
    apply integral_mono hdi (hgapi.const_mul _) fun r => ?_
    calc
      _ ≤ |deriv (F.test n) (Z r.toNNReal ω) * D r.toNNReal ω| := le_abs_self _
      _ = |deriv (F.test n) (Z r.toNNReal ω)| * |D r.toNNReal ω| := abs_mul _ _
      _ ≤ 1 * ((L : ℝ) * |Z r.toNNReal ω|) :=
        mul_le_mul (F.slope_bound n _) (by simpa only [Real.dist_eq, D, Z] using (hb.dist_le_mul
          (S.path r.toNNReal ω) (hsD _) (R.path r.toNNReal ω) (hrD _))) (abs_nonneg _) (by norm_num)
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
    have hv := integral_mono (hqi.const_mul (1 / 2 : ℝ)) (integrable_const (F.correction n : ℝ))
      (fun r => by simpa only [q, Z, K, mul_assoc] using
        F.curvature_noise n (S.path r.toNNReal ω) (hsD _) (R.path r.toNNReal ω) (hrD _))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul] at hv
    simpa only [mul_comm] using hv
  have hit := hi T
  change F.test n (Z T ω) - F.test n (Z 0 ω) = I T ω + _ + _ + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), q r) at hit
  change F.test n (Z T ω) - F.test n (Z 0 ω) ≤ _
  linarith only [hit, hreg, hdle, hqle]


set_option backward.isDefEq.respectTransparency false in
/-- Actual canonical local integrals are indistinguishable when their
continuous integrands agree on one common full event. -/
theorem continuousLocalIto_congr_ae (K L : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hKL : ∀ᵐ ω ∂P, ∀ t, K t ω = L t ω) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
      continuousLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  obtain ⟨_, _, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind L hLa hLc
  let Ln := fun n t ω => realAmplitudeClip n (L t ω)
  have hLna (n) : StronglyAdapted ℱ (Ln n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hLa t)
  have hLnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n t ω) :=
    hLc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hLnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Ln n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => realAmplitudeClip_bound _ _
  have hKI (n) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    (Ln n) (hLna n) (hLnc n) n (hLnb n) (I n) (hIf n).2.2.1 (hIf n).2.2.2.2
  filter_upwards [hLc, hKL, hchar, ae_all_iff.mpr hKI] with ω hl hkl hc hki
  intro T
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hl.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖L s ω‖ ≤ (n : ℝ) :=
    (hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C)
  have he : ∀ s ≤ T, K s ω = Ln n s ω := fun s hs =>
    (hkl s).trans (realAmplitudeClip_eq_of_bound n _ (hb s hs)).symm
  exact (hki n T he T le_rfl).trans (hc T n hb T le_rfl).symm

/-- Equality of the actual solution paths determines the signed regulator net
through the actual stochastic equations. Individual pushes are not identified
when the two walls touch. -/
theorem ReflectedSolution.regulator_net_unique (S R : LocalSol)
    (hp : ∀ᵐ ω ∂P, ∀ t, S.path t ω = R.path t ω) :
    ∀ᵐ ω ∂P, ∀ t, S.lowerPush ω t - S.upperPush ω t = R.lowerPush ω t - R.upperPush ω t := by
  have hnoise := continuousLocalIto_congr_ae (hB := hB) (hBa := hBa) (hind := hind)
    (fun t ω => σ (S.path t ω)) (fun t ω => σ (R.path t ω))
    S.noise_adapted R.noise_adapted S.noise_continuous R.noise_continuous
    (hp.mono fun ω h t => congrArg σ (h t))
  have heq (T : ℝ≥0) : (fun ω => S.lowerPush ω T - S.upperPush ω T) =ᵐ[P]
      (fun ω => R.lowerPush ω T - R.upperPush ω T) := by
    filter_upwards [hp, hnoise, S.integral_equation T, R.integral_equation T] with ω hpω hn hs hr
    have hd : (∫ r in Ioc (0 : ℝ) (T : ℝ), b (S.path r.toNNReal ω)) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), b (R.path r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _hr
      change b (S.path r.toNNReal ω) = b (R.path r.toNNReal ω)
      rw [hpω r.toNNReal]
    rw [hpω T, hpω 0, hd, hn T] at hs
    linarith only [hs, hr]
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S.lowerPush ω t - S.upperPush ω t) := by
    filter_upwards [S.continuous_lower, S.continuous_upper] with ω hl hu
    exact hl.sub hu
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R.lowerPush ω t - R.upperPush ω t) := by
    filter_upwards [R.continuous_lower, R.continuous_upper] with ω hl hu
    exact hl.sub hu
  exact continuous_process_indistinguishable _ _ hSc hRc heq

end InterlacingDiffusions.Stochastic
