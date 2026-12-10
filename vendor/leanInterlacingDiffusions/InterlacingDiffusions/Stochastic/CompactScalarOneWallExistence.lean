module

public import InterlacingDiffusions.Stochastic.CompactScalarOneWallData
public import InterlacingDiffusions.Stochastic.OneWallInitialLocalization
public import InterlacingDiffusions.Analysis.DiffusionDriftExtensionYW

/-! Actual one-wall continuation with coefficients specified on a closed
compact interval and reflection at one of its ends. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section Existence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

include hnull in
private theorem exists_constant_oneWall_with_adapted_push
    (b σ : ℝ → ℝ) (Lb Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hbb : ∀ x, ‖b x‖ ≤ (Cb : ℝ)) (hσb : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ))
    (isLower : Bool) (l u : ℝ) (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (k : Ω → StieltjesFunction ℝ≥0)
        (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)),
      (∀ ω, X 0 ω = ξ ω) ∧
      StronglyAdapted ℱ (fun t ω => k ω t) ∧
      (∀ ω, Continuous (k ω)) ∧ (∀ ω, k ω 0 = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, if isLower then l ≤ X t ω else X t ω ≤ u) ∧
      (∀ ω, ∀ᵐ t ∂(k ω).measure, X t ω = (if isLower then l else u)) ∧
      (∀ᵐ ω ∂P, ∀ t,
        X t ω - ξ ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) -
          (if isLower then k ω t else -k ω t) =
          continuousLocalIto hB ℱ hBa hind (fun t ω => σ (X t ω))
            (fun t => hσ.comp_stronglyMeasurable (hXa t))
            (hXc.mono fun _ hc => hσ.comp hc) t ω) := by
  have hbg (x : ℝ) : ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|) :=
    (hbb x).trans (le_mul_of_one_le_right Cb.coe_nonneg (by linarith [abs_nonneg x]))
  have hσg (x : ℝ) : ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|) :=
    (hσb x).trans (le_mul_of_one_le_right Cσ.coe_nonneg (by linarith [abs_nonneg x]))
  let wall : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall isLower l u
  have hwa : Adapted ℱ (fun t ω => wall ω t) := fun _ => measurable_const
  cases isLower
  · obtain ⟨S⟩ := exists_oneUpperWallGlobalSolution_unbounded_initial hB ℱ hBa hind hnull
      b σ Lb Cb Cσ hb hσ hρ K hnoise hbg hσg ξ hξa wall hwa (fun ω => (hξ ω).2)
    obtain ⟨k, hkc, hk0, hka, hke, hcontact⟩ := S.exists_adapted_pushStieltjes hnull
    refine ⟨S.path, k, S.adapted, S.continuous_path, S.initial, hka, hkc, hk0,
      S.wall_bound, hcontact, ?_⟩
    filter_upwards [S.integral_equation, hke] with ω he hk t
    simpa only [Bool.false_eq_true, ite_false, sub_neg_eq_add, hk t] using he t
  · obtain ⟨S⟩ := exists_oneLowerWallGlobalSolution_unbounded_initial hB ℱ hBa hind hnull
      b σ Lb Cb Cσ hb hσ hρ K hnoise hbg hσg ξ hξa wall hwa (fun ω => (hξ ω).1)
    obtain ⟨k, hkc, hk0, hka, hke, hcontact⟩ := S.exists_adapted_pushStieltjes hnull
    refine ⟨S.path, k, S.adapted, S.continuous_path, S.initial, hka, hkc, hk0,
      S.wall_bound, hcontact, ?_⟩
    filter_upwards [S.integral_equation, hke] with ω he hk t
    simpa only [ite_true, hk t] using he t

include hnull in
/-- A same-basis scalar continuation from any measurable start in the compact
interval, with the actual physical push at one selected wall and the genuine
opposite artificial cutoff. The coefficient extensions are constructed by
compact retraction. In every prefix equation their values equal the original
coefficients on the actual state, including at the reflecting endpoint. -/
theorem exists_compactScalarOneWallSolution
    (b σ : ℝ → ℝ) (isLower : Bool) (l u : ℝ) (hlu : l ≤ u) (Lb : ℝ≥0)
    (hb : LipschitzOnWith Lb b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) :
    Nonempty (CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ) := by
  let be := Analysis.retractCoefficient b l u hlu
  let σe := Analysis.retractCoefficient σ l u hlu
  obtain ⟨Cb, hbe, hbeeq, hbb⟩ := Analysis.bounded_lipschitz_drift_extension_Icc b l u hlu Lb hb
  have hσe : Continuous σe := (Analysis.retractCoefficient_uniformContinuous hlu hσ).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hσb (x : ℝ) : ‖σe x‖ ≤ (Real.toNNReal C : ℝ) :=
    Analysis.retractCoefficient_bounded hlu _
      (fun y hy => (hC y hy).trans (Real.le_coe_toNNReal C)) x
  obtain ⟨X, k, hXa, hXc, hX0, hka, hkc, hk0, hWall, hContact, hEq⟩ :=
    exists_constant_oneWall_with_adapted_push hB ℱ hBa hind hnull be σe Lb Cb C.toNNReal hbe hσe
      hρ K (fun _ _ => Analysis.yw_bound_retractCoefficient hlu hρ K hnoise)
      hbb hσb isLower l u ξ hξa hξ
  obtain ⟨z, hza, hz0, hzX⟩ := exists_continuous_adapted_initial_repair ℱ hnull
    ξ hξa X hXa hXc (Eventually.of_forall hX0)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => z ω t
  have hzc (ω : Ω) : Continuous (Z · ω) := (z ω).continuous
  have hZwall : ∀ᵐ ω ∂P, ∀ t, if isLower then l ≤ Z t ω else Z t ω ≤ u := by
    filter_upwards [hWall, hzX] with ω hw he t
    change (if isLower then l ≤ z ω t else z ω t ≤ u)
    rw [he t]
    exact hw t
  have hZcontact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(k ω).measure,
      Z t ω = (if isLower then l else u) := by
    filter_upwards [hzX] with ω he
    exact (hContact ω).mono fun t ht => (he t).trans ht
  let Kz : ℝ≥0 → Ω → ℝ := fun t ω => σe (Z t ω)
  have hKza : StronglyAdapted ℱ Kz := fun t => hσe.comp_stronglyMeasurable (hza t)
  have hKzc : ∀ᵐ ω ∂P, Continuous (Kz · ω) :=
    Eventually.of_forall fun ω => hσe.comp (hzc ω)
  have hIt := continuousLocalIto_congr_ae (hB := hB) (hBa := hBa) (hind := hind)
    (fun t ω => σe (X t ω)) Kz
    (fun t => hσe.comp_stronglyMeasurable (hXa t)) hKza
    (hXc.mono fun ω hc => hσe.comp hc) hKzc
    (hzX.mono fun ω he t => congrArg σe (he t).symm)
  refine ⟨⟨z, k, hza, hz0, hka, hkc, hk0, hZwall, hZcontact, ?_⟩⟩
  intro T
  have hDom : ∀ᵐ ω ∂P, ∀ t ≤ compactScalarOneWallExit isLower l u Z T ω, Z t ω ∈ Icc l u := by
    filter_upwards [hZwall] with ω hw t ht
    have h0 : Z 0 ω ∈ Icc l u := by
      change z ω 0 ∈ Icc l u
      rw [hz0 ω]
      exact hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (hzc ω) h0 hw ht
  refine ⟨{
    path := Z
    noise := Kz
    drift := fun t ω => be (Z t ω)
    push := k
    adapted := hza
    continuous_path := Eventually.of_forall hzc
    continuous_push := Eventually.of_forall hkc
    push_zero := Eventually.of_forall hk0
    push_adapted := hka
    wall_bound := hZwall.mono fun ω hw t _ => by
      cases isLower <;> simpa [compactScalarOneWall] using hw t
    contact := hZcontact.mono fun _ hc => ae_restrict_of_ae hc
    noise_adapted := hKza
    noise_continuous := hKzc
    drift_adapted := fun t => hbe.continuous.comp_stronglyMeasurable (hza t)
    drift_continuous := Eventually.of_forall fun ω => hbe.continuous.comp (hzc ω)
    drift_integrable := Eventually.of_forall fun ω _ _ =>
      (hbe.continuous.comp ((hzc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    noise_prefix := hDom.mono fun ω h t ht => Analysis.retractCoefficient_eq hlu (h t ht)
    drift_prefix := hDom.mono fun ω h t ht => hbeeq _ (h t ht)
    integral_equation := ?_
  }, rfl, rfl⟩
  filter_upwards [hzX, hEq, hIt] with ω he hE hI t _
  have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), be (Z r.toNNReal ω)) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), be (X r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    exact congrArg be (he r.toNNReal)
  change z ω t - z ω 0 - _ - _ = continuousLocalIto hB ℱ hBa hind Kz hKza hKzc t ω
  rw [hDrift, hz0 ω, he t, ← hI t]
  exact hE t

end Existence

end InterlacingDiffusions.Stochastic
