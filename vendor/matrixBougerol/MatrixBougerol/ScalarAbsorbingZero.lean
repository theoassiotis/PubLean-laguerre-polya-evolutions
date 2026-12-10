module

public import MatrixBougerol.ScalarFiniteDriverContinuousIto
public import MatrixBougerol.ArctanLyapunov
public import MatrixBougerol.BoundedNonnegativeSDEGronwall

/-! A nonnegative continuous canonical SDE with coefficients bounded by a
constant times its state cannot leave zero. No state moments are assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.ScalarFiniteDriverContinuousIto MatrixBougerol.ArctanLyapunov
open MatrixBougerol.BoundedNonnegativeSDEGronwall

namespace MatrixBougerol.ScalarAbsorbingZero

theorem scalar_absorbing_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U a : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
    (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (K : Fin m → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hU0 : U 0 =ᵐ[P] 0) (hUn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ U t ω)
    (C : ℝ≥0) (D : Fin m → ℝ≥0)
    (hab : ∀ᵐ ω ∂P, ∀ t, |a t ω| ≤ (C : ℝ) * U t ω)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, |K j t ω| ≤ (D j : ℝ) * U t ω)
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω) :
    ∀ᵐ ω ∂P, ∀ t, U t ω = 0 := by
  have hai : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    hac.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  obtain ⟨hLa, hLc, hIto⟩ := continuous_finite_driver_scalar_ito_C2 B hB ℱ hBa hind hcross hjoint
    U a hai hUa hUc K hKa hKc hUI Real.arctan dg ddg contDiff_arctan_two
    hasDerivAt_arctan hasDerivAt_dg 1 2 norm_dg_le_one norm_ddg_le_two
  let V := fun t ω => Real.arctan (U t ω)
  let L := fun j t ω => dg (U t ω) * K j t ω
  let A := fun t ω => dg (U t ω) * a t ω + (1/2 : ℝ) * ddg (U t ω) * ∑ j, (K j t ω) ^ 2
  have hVa : StronglyAdapted ℱ V :=
    fun t => Real.continuous_arctan.comp_stronglyMeasurable (hUa t)
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    hUc.mono fun _ hc => Real.continuous_arctan.comp hc
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hUc, hac, ae_all_iff.mpr hKc] with ω hu ha hk
    exact ((continuous_dg.comp hu).mul ha).add
      ((continuous_const.mul (continuous_ddg.comp hu)).mul (continuous_finsetSum _ fun j _ => (hk j).pow 2))
  have hVb : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω ∧ V t ω ≤ (Real.toNNReal (Real.pi/2) : ℝ) := by
    filter_upwards [hUn] with ω hn
    intro t
    refine ⟨arctan_nonneg _ (hn t), ?_⟩
    have hb : |Real.arctan (U t ω)| ≤ Real.pi/2 := by
      simpa only [Real.norm_eq_abs] using norm_arctan_le_pi_div_two (U t ω)
    exact (le_abs_self _).trans (hb.trans (Real.le_coe_toNNReal _))
  have hLb j : ∀ᵐ ω ∂P, ∀ t, ‖L j t ω‖ ≤ (D j : ℝ) := by
    filter_upwards [hUn, hKb j] with ω hn hk
    intro t
    exact transformed_noise_bound _ (hn t) (D j) _ (hk t)
  have hV0 : V 0 =ᵐ[P] 0 := by
    filter_upwards [hU0] with ω hz
    change U 0 ω = 0 at hz
    change Real.arctan (U 0 ω) = 0
    rw [hz, Real.arctan_zero]
  have hAdom : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ (C : ℝ) * V t ω := by
    filter_upwards [hUn, hab] with ω hn ha
    intro t
    exact transformed_drift_le _ (hn t) _ (fun j => K j t ω) C (ha t)
  have hAI : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), dg (U r.toNNReal ω) * a r.toNNReal ω) +
        (1/2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
          ddg (U r.toNNReal ω) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω := by
    filter_upwards [hUc, hac, ae_all_iff.mpr hKc] with ω hu ha hk
    intro T
    have h1 : Continuous (fun t => dg (U t ω) * a t ω) := (continuous_dg.comp hu).mul ha
    have h2 : Continuous (fun t => ddg (U t ω) * ∑ j, K j t ω * K j t ω) :=
      (continuous_ddg.comp hu).mul (continuous_finsetSum _ fun j _ => (hk j).mul (hk j))
    have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((h1.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 T)
    have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((continuous_const : Continuous (fun _ : ℝ≥0 => (1/2 : ℝ))).mul h2).comp
        continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 T)
    dsimp only [Function.comp_def, Pi.mul_apply] at hi1 hi2
    have he : (fun r : ℝ => A r.toNNReal ω) = fun r =>
        dg (U r.toNNReal ω) * a r.toNNReal ω + (1/2 : ℝ) *
          (ddg (U r.toNNReal ω) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω) := by
      funext r
      dsimp only [A]
      simp only [pow_two]
      ring
    rw [he, integral_add hi1 hi2, integral_const_mul]
  have hVI : ∀ᵐ ω ∂P, ∀ T, V T ω - V 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j) T ω := by
    filter_upwards [hIto, hAI] with ω hi ha
    intro T
    have h := hi T
    change V T ω - V 0 ω = _ at h
    rw [ha T]
    linarith only [h]
  have hz := bounded_nonnegative_sde_eq_zero B hB ℱ hBa hind V A L hVa hVc hAc hLa hLc
    (Real.toNNReal (Real.pi/2)) D hVb hLb hV0 hVI (C : ℝ) C.coe_nonneg hAdom
  filter_upwards [hz] with ω hω
  intro t
  exact (arctan_eq_zero_iff (U t ω)).mp (hω t)

end MatrixBougerol.ScalarAbsorbingZero
