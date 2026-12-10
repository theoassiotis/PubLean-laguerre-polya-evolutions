module

public import LaguerrePolyaEvolutions.ReciprocalProbes
public import LaguerrePolyaEvolutions.ExponentialLaw
public import LaguerrePolyaEvolutions.LaplaceDerivative
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.HasLawExists

/-! Lemma 2.6 and equation (29) of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace LaguerrePolyaEvolutions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The positive random variable in (29), for the supplied rate-one exponentials. -/
noncomputable def positiveRandomVariable (g : EPlus) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  positiveDust g + ∑' i, positiveRoot g i * X i ω

private theorem exponential_nonneg_ae {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω := by
  apply ae_all_iff.mpr
  intro i
  have h := expOne_nonneg_ae
  rw [← (hX i).map_eq] at h
  exact (ae_map_iff (hX i).aemeasurable measurableSet_Ici).mp h

private theorem weighted_exp_integral {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) (g : EPlus) (i : ℕ) :
    ∫ ω, positiveRoot g i * X i ω ∂μ = positiveRoot g i := by
  have hi := (hX i).integral_comp (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [integral_const_mul, show (∫ ω, X i ω ∂μ) = 1 from hi.trans expOne_mean, mul_one]

private theorem weighted_exp_lintegral {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) (g : EPlus) :
    (∫⁻ ω, ∑' i, ‖positiveRoot g i * X i ω‖ₑ ∂μ) < ⊤ := by
  have hi (i : ℕ) : Integrable (fun ω => positiveRoot g i * X i ω) μ :=
    ((hX i).integrable expOne_integrable_id).const_mul _
  have hnorm (i : ℕ) :
      (∫ ω, ‖positiveRoot g i * X i ω‖ ∂μ) = positiveRoot g i := by
    refine (integral_congr_ae ?_).trans (weighted_exp_integral hX g i)
    filter_upwards [exponential_nonneg_ae hX] with ω hω
    exact Real.norm_of_nonneg (mul_nonneg (positiveRoot_nonneg g i) (hω i))
  rw [lintegral_tsum (fun i => (hi i).aemeasurable.enorm)]
  have hterm (i : ℕ) : (∫⁻ ω, ‖positiveRoot g i * X i ω‖ₑ ∂μ) =
      ENNReal.ofReal (positiveRoot g i) :=
    (ofReal_integral_norm_eq_lintegral_enorm (hi i)).symm.trans
      (congrArg ENNReal.ofReal (hnorm i))
  simp_rw [hterm]
  exact (summable_positiveRoot g).tsum_ofReal_lt_top

theorem ae_summable_positiveRandomVariable_terms {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) (g : EPlus) :
    ∀ᵐ ω ∂μ, Summable (fun i => positiveRoot g i * X i ω) := by
  have hm : AEMeasurable (fun ω => ∑' i, ‖positiveRoot g i * X i ω‖ₑ) μ :=
    AEMeasurable.tsum fun i => ((hX i).aemeasurable.const_mul _).enorm
  filter_upwards [ae_lt_top' hm (weighted_exp_lintegral hX g).ne] with ω hω
  exact (tsum_enorm_ne_top_iff_summable_norm.mp hω.ne).of_norm

theorem positiveRandomVariable_nonneg {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) (g : EPlus) :
    ∀ᵐ ω ∂μ, 0 ≤ positiveRandomVariable g X ω := by
  filter_upwards [exponential_nonneg_ae hX] with ω hω
  exact add_nonneg (positiveDust_nonneg g)
    (tsum_nonneg fun i => mul_nonneg (positiveRoot_nonneg g i) (hω i))

theorem integrable_positiveRandomVariable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) (g : EPlus) :
    Integrable (positiveRandomVariable g X) μ := by
  apply (integrable_const (positiveDust g)).add
  have hm : AEMeasurable (fun ω => ∑' i, positiveRoot g i * X i ω) μ :=
    AEMeasurable.tsum fun i => (hX i).aemeasurable.const_mul _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  exact (lintegral_mono (fun ω => enorm_tsum_le_tsum_enorm)).trans_lt
    (weighted_exp_lintegral hX g)

theorem integral_positiveRandomVariable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) expOne μ) (g : EPlus) :
    ∫ ω, positiveRandomVariable g X ω ∂μ = positiveGamma g := by
  have hsum := (integrable_positiveRandomVariable hX g).sub
    (integrable_const (positiveDust g))
  have hint : Integrable (fun ω => ∑' i, positiveRoot g i * X i ω) μ := by
    have hcancel : positiveRandomVariable g X - (fun _ => positiveDust g) =
        (fun ω => ∑' i, positiveRoot g i * X i ω) := by
      funext ω
      exact add_sub_cancel_left _ _
    rwa [hcancel] at hsum
  have hfinite : (∑' i, ∫⁻ ω, ‖positiveRoot g i * X i ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun i => ((hX i).aemeasurable.const_mul _).enorm)]
    exact (weighted_exp_lintegral hX g).ne
  unfold positiveRandomVariable
  rw [integral_add (integrable_const _) hint, integral_tsum
    (fun i => ((hX i).aemeasurable.const_mul _).aestronglyMeasurable) hfinite]
  simp_rw [weighted_exp_integral hX g]
  simp [positiveDust]

private theorem laplace_finite_product [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) expOne μ) (hInd : iIndepFun X μ)
    (g : EPlus) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (∫ ω, Real.exp (-s * (positiveDust g + ∑ i ∈ Finset.range n, positiveRoot g i * X i ω)) ∂μ) =
      Real.exp (-s * positiveDust g) * ∏ i ∈ Finset.range n, (1 + s * positiveRoot g i)⁻¹ := by
  let V (i : Fin n) (ω : Ω) : ℝ := Real.exp (-(s * positiveRoot g i) * X i ω)
  have hV : iIndepFun V μ :=
    (hInd.precomp Fin.val_injective).comp
      (fun i x => Real.exp (-(s * positiveRoot g i) * x)) (by intro i; fun_prop)
  have hVm (i : Fin n) : AEStronglyMeasurable (V i) μ := by
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      ((hX (i : ℕ)).aemeasurable.const_mul _)).aestronglyMeasurable
  have hprod (ω : Ω) :
      Real.exp (-s * (positiveDust g + ∑ i ∈ Finset.range n, positiveRoot g i * X i ω)) =
        Real.exp (-s * positiveDust g) * ∏ i : Fin n, V i ω := by
    rw [← Fin.sum_univ_eq_sum_range, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold V
    congr 1
    ring
  simp_rw [hprod]
  rw [integral_const_mul, hV.integral_fun_prod_eq_prod_integral hVm,
    ← Fin.prod_univ_eq_prod_range]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h := (hX (i : ℕ)).integral_comp
    (f := fun x => Real.exp (-(s * positiveRoot g i) * x))
    (by fun_prop)
  exact h.trans (by
    simpa only [one_div] using expOne_laplace _ (mul_nonneg hs (positiveRoot_nonneg g i)))

/-- Equation (29) for any family of independent rate-one exponential variables. -/
theorem positiveProbe_laplace [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) expOne μ) (hInd : iIndepFun X μ)
    (g : EPlus) {s : ℝ} (hs : 0 ≤ s) :
    positiveProbe g s = ∫ ω, Real.exp (-s * positiveRandomVariable g X ω) ∂μ := by
  have hlimit : Tendsto (fun n : ℕ =>
      ∫ ω, Real.exp (-s * (positiveDust g + ∑ i ∈ Finset.range n, positiveRoot g i * X i ω)) ∂μ)
      atTop (𝓝 (∫ ω, Real.exp (-s * positiveRandomVariable g X ω) ∂μ)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · apply Eventually.of_forall
      intro n
      have hsum : AEMeasurable
          (fun ω => ∑ i ∈ Finset.range n, positiveRoot g i * X i ω) μ := by
        exact Finset.aemeasurable_fun_sum _ fun i _ => (hX i).aemeasurable.const_mul _
      exact (Real.continuous_exp.measurable.comp_aemeasurable
        ((hsum.const_add _).const_mul _)).aestronglyMeasurable
    · refine ⟨1, Eventually.of_forall fun n => ?_⟩
      filter_upwards [exponential_nonneg_ae hX] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
        (add_nonneg (positiveDust_nonneg g)
          (Finset.sum_nonneg fun i _ => mul_nonneg (positiveRoot_nonneg g i) (hω i)))
    · filter_upwards [ae_summable_positiveRandomVariable_terms hX g] with ω hω
      exact Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.add hω.hasSum.tendsto_sum_nat).const_mul _)
  simp_rw [laplace_finite_product hX hInd g hs] at hlimit
  have hfactors := (multipliable_positiveFactors g s).inv₀
    (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (positiveFactors_tprod_ge_one g s hs)))
  have htprod := hfactors.hasProd.tendsto_prod_nat.const_mul (Real.exp (-s * positiveDust g))
  rw [positiveProbe_eq_prod g s hs]
  exact tendsto_nhds_unique htprod hlimit

/-- An existence form of (29) that can be consumed without a specified probability space. -/
theorem exists_positiveProbe_laplace (g : EPlus) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧
      (∫ x, x ∂ν) = positiveGamma g ∧
      ∀ s : ℝ, 0 ≤ s → positiveProbe g s = ∫ x, Real.exp (-s * x) ∂ν := by
  obtain ⟨Ω, m, P, X, _, hX, hInd, hP⟩ := exists_iid ℕ expOne
  let _ : MeasurableSpace Ω := m
  let _ : IsProbabilityMeasure P := hP
  let Y := positiveRandomVariable g X
  have hY := (integrable_positiveRandomVariable hX g).aemeasurable
  refine ⟨P.map Y, ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  · exact (ae_map_iff hY measurableSet_Ici).mpr (positiveRandomVariable_nonneg hX g)
  · exact (integral_map (f := fun x : ℝ => x) hY
      aestronglyMeasurable_id).trans (integral_positiveRandomVariable hX g)
  · intro s hs
    rw [integral_map (f := fun x : ℝ => Real.exp (-s * x)) hY (by fun_prop)]
    exact positiveProbe_laplace hX hInd g hs

/-- Equation (30) for the positive reciprocal evaluations. -/
theorem norm_iteratedDeriv_positiveProbe_le (g : EPlus) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    |iteratedDeriv n (positiveProbe g) s| ≤ ((n : ℝ) / (Real.exp 1 * s)) ^ n := by
  obtain ⟨ν, hν, hnonneg, _, heq⟩ := exists_positiveProbe_laplace g
  let _ : IsProbabilityMeasure ν := hν
  have hlocal : positiveProbe g =ᶠ[𝓝 s] nonnegLaplace ν := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact heq t (le_of_lt ht)
  rw [hlocal.iteratedDeriv_eq n]
  exact norm_iteratedDeriv_nonnegLaplace_le ν hnonneg n hs

end LaguerrePolyaEvolutions
