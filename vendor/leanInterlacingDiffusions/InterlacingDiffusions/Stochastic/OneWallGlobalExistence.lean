module

public import InterlacingDiffusions.Stochastic.OneWallGlobalExistenceData
public import InterlacingDiffusions.Stochastic.OneWallExistenceFamily
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyFamily
public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyTail
public import InterlacingDiffusions.Stochastic.OneWallClockExhaustionFamily
import Mathlib.Tactic

/-! Genuine global one-lower-wall construction from the actual finite family.
Consistency, growth tails and exhaustion are proved at the final point of use.
The original diffusion coefficient is identified inside the actual canonical
local integral, on one event containing all finite times. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Internal assembly from the actual finite family and its exhaustion proof.
The final existence producer below supplies both rather than assuming them. -/
def oneLowerWallGlobalSolutionOfFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {M : ℝ≥0} {ξ : Ω → ℝ} {l : Ω → C(ℝ≥0, ℝ)}
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (hl : Adapted ℱ (fun t ω => l ω t))
    (Lb : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hcover : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      T < oneWallExistenceClock F.data l M n ω) :
    OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l := by
  let τ := oneWallExistenceClock F.data l M
  let V := fun n => additiveReflectedPath (F.data n)
  let L := fun n t ω => additiveReflectedLower (F.data n) ω t
  let X := ywLifetimePatch V
  let R := ywLifetimePatch L
  have hcons := F.path_push_consistent hl Lb hb hρ K hnoise
  have hVcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → V n t ω = V m t ω :=
    fun n m => (hcons n m).mono fun _ h t ht => (h t ht).1
  have hLcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → L n t ω = L m t ω :=
    fun n m => (hcons n m).mono fun _ h t ht => (h t ht).2
  have hLa (n) : StronglyAdapted ℱ (L n) := by
    simpa only [F.prefix_push n] using (F.prefix_data n).push_adapted
  have hXa : StronglyAdapted ℱ X := ywLifetimePatch_stronglyAdapted ℱ V F.path_adapted
  have hRa : StronglyAdapted ℱ R := ywLifetimePatch_stronglyAdapted ℱ L hLa
  have hp := ywLifetimePatch_prefix_agreement_of_eventual_coverage P τ hcover V hVcons
  have hR := ywLifetimePatch_prefix_agreement_of_eventual_coverage P τ hcover L hLcons
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    ywLifetimePatch_continuous_of_eventual_coverage P τ hcover V hVcons
      (fun n => Eventually.of_forall fun ω => (Reflection.globalMap (F.data n ω)).continuous)
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) :=
    ywLifetimePatch_continuous_of_eventual_coverage P τ hcover L hLcons
      (fun n => Eventually.of_forall fun ω => (Reflection.globalSolution (F.data n ω)).continuous_lower)
  have hRm : ∀ᵐ ω ∂P, Monotone (fun t => R t ω) :=
    ywLifetimePatch_monotone_of_eventual_coverage P τ hcover L hLcons
      (fun n => Eventually.of_forall fun ω => (additiveReflectedLower (F.data n) ω).mono)
  have hX0 : ∀ ω, X 0 ω = ξ ω := ywLifetimePatch_const_initial V ξ F.initial
  have hR0 : ∀ ω, R 0 ω = 0 := ywLifetimePatch_const_initial L (fun _ => 0)
    (fun n ω => (Reflection.globalSolution (F.data n ω)).lower_zero)
  have hKa : StronglyAdapted ℱ (fun t ω => σ (X t ω)) :=
    fun t => hσ.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => σ (X t ω)) := hXc.mono fun _ h => hσ.comp h
  have hcoeff (n) : ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω →
      (F.prefix_data n).noise t ω = σ (X t ω) := by
    filter_upwards [hp, (F.prefix_data n).noise_prefix] with ω h hn t ht
    rw [hn t ht, F.prefix_path n]
    exact congrArg σ (h n t ht)
  have hIto (n) := continuousLocalIto_congr_on_prefix (hB := hB) (hBa := hBa) (hind := hind)
    (F.prefix_data n).noise (fun t ω => σ (X t ω)) (F.prefix_data n).noise_adapted hKa
    (F.prefix_data n).noise_continuous hKc (τ n) (hcoeff n)
  refine {
    path := X
    push := R
    adapted := hXa
    push_adapted := hRa
    initial := hX0
    push_zero := hR0
    continuous_path := hXc
    continuous_push := hRc
    monotone_push := hRm
    wall_bound := ?_
    local_regulator := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_integrable := ?_
    integral_equation := ?_ }
  · filter_upwards [hcover, hp, ae_all_iff.mpr (fun n => (F.prefix_data n).wall_bound)]
      with ω hc h hw t
    obtain ⟨n, hn⟩ := (hc t).exists
    have hbound := hw n t hn.le
    change l ω t ≤ (F.prefix_data n).path t ω at hbound
    rw [F.prefix_path n] at hbound
    exact hbound.trans_eq (h n t hn.le)
  · filter_upwards [hcover, hp, hR,
      ae_all_iff.mpr (fun n => (F.prefix_data n).continuous_push),
      ae_all_iff.mpr (fun n => (F.prefix_data n).push_zero),
      ae_all_iff.mpr (fun n => (F.prefix_data n).contact)] with ω hc hx hr hcont hzero hcontact T
    obtain ⟨n, hn⟩ := (hc T).exists
    refine ⟨(F.prefix_data n).push ω, hcont n, hzero n, ?_, ?_⟩
    · intro t ht
      rw [F.prefix_push n]
      exact hr n t (ht.trans hn.le)
    · have h := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hn.le) (hcontact n)
      filter_upwards [h, ae_restrict_mem measurableSet_Iic] with t ht hmem
      rw [F.prefix_path n] at ht
      exact (hx n t (hmem.trans hn.le)).symm.trans ht
  · filter_upwards [hXc] with ω hc s t
    exact ((hb.continuous.comp hc).comp continuous_real_toNNReal).intervalIntegrable s t
  · filter_upwards [hcover, hp, hR, ae_all_iff.mpr hIto,
      ae_all_iff.mpr (fun n => (F.prefix_data n).drift_prefix),
      ae_all_iff.mpr (fun n => (F.prefix_data n).integral_equation)] with ω hc hx hr hi hd he T
    obtain ⟨n, hn⟩ := (hc T).exists
    have hdint : (∫ r in Ioc (0 : ℝ) (T : ℝ), (F.prefix_data n).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hmem
      have hrt : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hmem.2
      change (F.prefix_data n).drift r.toNNReal ω = b (X r.toNNReal ω)
      rw [hd n _ (hrt.trans hn.le), F.prefix_path n]
      exact congrArg b (hx n _ (hrt.trans hn.le))
    have h := he n T hn.le
    simp only [ite_true, F.prefix_path n, F.prefix_push n] at h
    have hxT : additiveReflectedPath (F.data n) T ω = X T ω := hx n T hn.le
    have hrT : additiveReflectedLower (F.data n) ω T = R T ω := hr n T hn.le
    rw [hxT, F.initial n ω, hrT, hdint] at h
    exact h.trans (hi n T hn.le)

/-- Genuine global existence on the real state domain with one supplied
continuous moving lower wall. All family, consistency and exhaustion inputs
are constructed from the stated YW and linear-growth hypotheses. -/
theorem exists_oneLowerWallGlobalSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb M Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hinit : ∀ ω, l ω 0 ≤ ξ ω)
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ)) :
    Nonempty (OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) := by
  obtain ⟨F⟩ := exists_oneWallExistenceFamily hB ℱ hBa hind hnull b σ Lb M hb hσ
    hρ K hnoise ξ hξa l hl hinit hl0 hξ0
  have htail := F.upper_hit_geometric_tail Cb Cσ hb.continuous hσ hbg hσg hl0 hξ0
  have hcover := oneWallExistenceClock_ae_eventually_covers P F.data l M htail
  exact ⟨oneLowerWallGlobalSolutionOfFamily F hl Lb hb hσ hρ K hnoise hcover⟩

end InterlacingDiffusions.Stochastic
