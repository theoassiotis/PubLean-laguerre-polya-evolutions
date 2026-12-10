module

public import LaguerreEvolution.Internal.JacobiCollisionOccupation
public import LaguerreEvolution.Internal.GeneralLaguerreTestLimit
public import LaguerreEvolution.Internal.LaguerreUniformDriftL1
public import LaguerreEvolution.Internal.LaguerreEndpointTestRateBound
public import LaguerreEvolution.Internal.EndpointOccupationSafeTest
import Mathlib.Tactic

/-! Endpoint occupation for a fixed actual strict Laguerre source family and its
chosen nonnegative path limit. No source equation is required for the limit. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

lemma laguerre_endpoint_bounded_path_time_integral_norm
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (C : ℝ)
    (hg : ∀ z, (∀ i, 0 ≤ z i) → |g z| ≤ C)
    (Z : ℝ≥0 → Ω → Fin n → ℝ)
    (hZ : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Z t ω i) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ‖∫ t in Ioc (0 : ℝ) (T : ℝ), g (Z t.toNNReal ω)‖ ≤ C * T := by
  filter_upwards [hZ] with ω hz
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
    (f := fun t : ℝ => g (Z t.toNNReal ω))
    (Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hg _ (hz _)))
  simpa only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal T.coe_nonneg] using hh

lemma laguerre_endpoint_bounded_path_time_integral_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgc : Continuous g) (C : ℝ)
    (hg : ∀ z, (∀ i, 0 ≤ z i) → |g z| ≤ C)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Z t ω i) (T : ℝ≥0) :
    Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), g (Z t.toNNReal ω)) P := by
  apply (integrable_const (C * (T : ℝ))).mono'
    (continuous_process_time_integral_aestronglyMeasurable P (fun t ω => g (Z t ω))
      (fun t => hgc.comp_aestronglyMeasurable (hZm t))
      (hZc.mono fun _ hc => hgc.comp hc) T)
  exact laguerre_endpoint_bounded_path_time_integral_norm P n g C hg Z hZ T

lemma laguerre_endpoint_expected_time_integrals_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgc : Continuous g) (C : ℝ)
    (hg : ∀ z, (∀ i, 0 ≤ z i) → |g z| ≤ C)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ k t, AEStronglyMeasurable (X k t) P)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ X k t ω i)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) (T : ℝ≥0) :
    Tendsto (fun k => ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (X k t.toNNReal ω)) ∂P)
      atTop (𝓝 (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (Y t.toNNReal ω)) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C * (T : ℝ))
    (fun k => (laguerre_endpoint_bounded_path_time_integral_integrable P n g hgc C hg (X k)
      (hXm k) (hXc k) (hX k) T).aestronglyMeasurable) (integrable_const _)
  · exact fun k => laguerre_endpoint_bounded_path_time_integral_norm P n g C hg (X k) (hX k) T
  · have hC : 0 ≤ C := le_trans (abs_nonneg (g 0)) (hg 0 (fun _ => le_rfl))
    exact (laguerre_orthant_bounded_drift_integrals_tendsto n g hgc ⟨C,hC⟩
      (fun z hz => by change ‖g z‖ ≤ C; simpa only [Real.norm_eq_abs] using hg z hz) X Y hXc hX hlim).mono
      (fun _ h => h T)

lemma laguerre_endpointOccupationLeadingWeight_bounds (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (z : Fin (r + k) → ℝ) (hz : (∀ i, 0 ≤ z i)) :
    0 ≤ endpointOccupationLeadingWeight r k ε δ z ∧
      endpointOccupationLeadingWeight r k ε δ z ≤ Fintype.card (Equiv.Perm (Fin (r + k))) := by
  have hh (σ : Equiv.Perm (Fin (r + k))) :=
    endpointOccupationPsi_deriv_bounds ε hε (endpointClusterSum r (z ∘ σ))
      (endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz (σ i)))
  have hp (σ : Equiv.Perm (Fin (r + k))) :
      0 ≤ deriv (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ)) *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ) ∧
      deriv (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ)) *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ) ≤ 1 := by
    obtain ⟨hχ0, hχ1⟩ := endpointOccupationChi_bounds δ (endpointClusterSum r (z ∘ σ))
    obtain ⟨hE0, hE1⟩ := endpointOccupationExternal_bounds r k δ (z ∘ σ)
    exact ⟨mul_nonneg (mul_nonneg (hh σ).1 hχ0) hE0,
      (mul_le_of_le_one_right (mul_nonneg (hh σ).1 hχ0) hE1).trans
        ((mul_le_of_le_one_right (hh σ).1 hχ1).trans (hh σ).2)⟩
  exact ⟨Finset.sum_nonneg (fun σ _ => (hp σ).1), by
    simpa only [endpointOccupationLeadingWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (r + k))))) (fun σ _ => (hp σ).2)⟩

lemma laguerre_endpointOccupationCurvatureWeight_bounds (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (z : Fin (r + k) → ℝ) (hz : (∀ i, 0 ≤ z i)) :
    0 ≤ endpointOccupationCurvatureWeight r k ε δ z ∧
      endpointOccupationCurvatureWeight r k ε δ z ≤ Fintype.card (Equiv.Perm (Fin (r + k))) := by
  have hp (σ : Equiv.Perm (Fin (r + k))) :
      0 ≤ |endpointClusterSum r (z ∘ σ) * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ) ∧
      |endpointClusterSum r (z ∘ σ) * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ) ≤ 1 := by
    have h := endpointOccupationPsi_curvature_bound ε hε (endpointClusterSum r (z ∘ σ))
      (endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz (σ i)))
    obtain ⟨hχ0, hχ1⟩ := endpointOccupationChi_bounds δ (endpointClusterSum r (z ∘ σ))
    obtain ⟨hE0, hE1⟩ := endpointOccupationExternal_bounds r k δ (z ∘ σ)
    exact ⟨mul_nonneg (mul_nonneg (abs_nonneg _) hχ0) hE0,
      (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hχ0) hE1).trans
        ((mul_le_of_le_one_right (abs_nonneg _) hχ1).trans h)⟩
  exact ⟨Finset.sum_nonneg (fun σ _ => (hp σ).1), by
    simpa only [endpointOccupationCurvatureWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (r + k))))) (fun σ _ => (hp σ).2)⟩

lemma laguerre_endpointOccupationLeadingWeight_tendsto (r k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin (r + k) → ℝ) (hz : (∀ i, 0 ≤ z i)) :
    Tendsto (fun ε : ℝ => endpointOccupationLeadingWeight r k ε δ z) (𝓝[>] 0)
      (𝓝 (endpointOccupationZeroWeight r k δ z)) := by
  unfold endpointOccupationLeadingWeight endpointOccupationZeroWeight
  apply tendsto_finsetSum
  intro σ _
  have hs := endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz (σ i))
  have hh := ((endpointOccupationPsi_deriv_tendsto (endpointClusterSum r (z ∘ σ)) hs).mul_const
    (endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)))).mul_const
      (endpointOccupationExternal r k δ (z ∘ σ))
  by_cases h0 : endpointClusterSum r (z ∘ σ) = 0
  · simpa only [h0, ite_true, mul_one, endpointOccupationChi_one δ hδ 0 (by positivity)] using hh
  · simpa only [ite_eq_right h0, zero_mul] using hh

lemma laguerre_endpointOccupationCurvatureWeight_tendsto (r k : ℕ) (δ : ℝ)
    (z : Fin (r + k) → ℝ) (hz : (∀ i, 0 ≤ z i)) :
    Tendsto (fun ε : ℝ => endpointOccupationCurvatureWeight r k ε δ z) (𝓝[>] 0) (𝓝 0) := by
  unfold endpointOccupationCurvatureWeight
  have hh := tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (r + k)))) (fun σ _ =>
    (((endpointOccupationPsi_curvature_tendsto (endpointClusterSum r (z ∘ σ))
      (endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz (σ i)))).abs.mul_const
        (endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)))).mul_const
          (endpointOccupationExternal r k δ (z ∘ σ))))
  simpa only [abs_zero, zero_mul, Finset.sum_const_zero] using hh

lemma laguerre_endpoint_expected_time_integrals_filter_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : ℝ → (Fin n → ℝ) → ℝ) (g₀ : (Fin n → ℝ) → ℝ)
    (hgc : ∀ ε : ℝ, 0 < ε → Continuous (g ε)) (C : ℝ)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ z, (∀ i, 0 ≤ z i) → |g ε z| ≤ C)
    (hpoint : ∀ z, (∀ i, 0 ≤ z i) →
      Tendsto (fun ε : ℝ => g ε z) (𝓝[>] 0) (𝓝 (g₀ z)))
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Z t ω i) (T : ℝ≥0) :
    Tendsto (fun ε : ℝ => ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g ε (Z t.toNNReal ω)) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g₀ (Z t.toNNReal ω)) ∂P)) := by
  have hinner : ∀ᵐ ω ∂P, Tendsto (fun ε : ℝ => ∫ t in Ioc (0 : ℝ) (T : ℝ),
      g ε (Z t.toNNReal ω)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc (0 : ℝ) (T : ℝ), g₀ (Z t.toNNReal ω))) := by
    filter_upwards [hZc, hZ] with ω hc hz
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (((hgc ε hε).comp hc).comp continuous_real_toNNReal).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun t => by
        simpa only [Real.norm_eq_abs] using hg ε hε _ (hz _)
    · exact integrable_const _
    · exact Eventually.of_forall fun t => hpoint _ (hz _)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C * (T : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (laguerre_endpoint_bounded_path_time_integral_integrable P n (g ε) (hgc ε hε) C
      (hg ε hε) Z hZm hZc hZ T).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact laguerre_endpoint_bounded_path_time_integral_norm P n (g ε) C (hg ε hε) Z hZ T
  · exact integrable_const _
  · exact hinner

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_endpoint_expected_source_rate_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (d θ c ε C A : ℝ) (_hε : 0 ≤ ε) (_hC : 0 ≤ C)
    (L Q G : (Fin n → ℝ) → ℝ) (hLc : Continuous L) (hQc : Continuous Q)
    (CL CQ : ℝ) (hLb : ∀ z, (∀ i, 0 ≤ z i) → |L z| ≤ CL)
    (hQb : ∀ z, (∀ i, 0 ≤ z i) → |Q z| ≤ CQ)
    (hpoint : ∀ z, (∀ i, 0 ≤ z i) → Function.Injective z →
      c * L z - 2 * Q z - ε * C * (1 + ∑ i, |laguerreItoDrift n d θ z i|) ≤ G z)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Z t ω i)
    (hZs : ∀ᵐ ω ∂P, ∀ t, Function.Injective (Z t ω)) (T : ℝ≥0)
    (hDi : Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |laguerreItoDrift n d θ (Z t.toNNReal ω) i|) P)
    (hGpath : ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ => G (Z t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)))
    (hGi : Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), G (Z t.toNNReal ω)) P)
    (hGmean : (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), G (Z t.toNNReal ω)) ∂P) ≤ A) :
    c * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), L (Z t.toNNReal ω)) ∂P) -
      2 * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), Q (Z t.toNNReal ω)) ∂P) ≤
      A + ε * C * ((T : ℝ) + ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |laguerreItoDrift n d θ (Z t.toNNReal ω) i|) ∂P) := by
  have hLi := laguerre_endpoint_bounded_path_time_integral_integrable P n L hLc CL hLb Z hZm hZc hZ T
  have hQi := laguerre_endpoint_bounded_path_time_integral_integrable P n Q hQc CQ hQb Z hZm hZc hZ T
  let LD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), L (Z t.toNNReal ω)
  let QD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), Q (Z t.toNNReal ω)
  let DD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), ∑ i, |laguerreItoDrift n d θ (Z t.toNNReal ω) i|
  let GD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), G (Z t.toNNReal ω)
  have hpath : ∀ᵐ ω ∂P, c * LD ω - 2 * QD ω - ε * C * ((T : ℝ) + DD ω) ≤ GD ω := by
    filter_upwards [hZc, hZ, hZs, hGpath] with ω hc hz hs hgi
    have hli : IntegrableOn (fun t : ℝ => L (Z t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hLc.comp hc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
    have hqi : IntegrableOn (fun t : ℝ => Q (Z t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hQc.comp hc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
    have hdi : IntegrableOn (fun t : ℝ => ∑ i, |laguerreItoDrift n d θ (Z t.toNNReal ω) i|)
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply integrable_finsetSum
      intro i _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((((laguerreItoDrift_continuous_along n d θ (fun t => Z t ω) hc hs i).abs).comp continuous_real_toNNReal).intervalIntegrable 0 T)
    have hh := integral_mono_ae
      (((hli.const_mul c).sub (hqi.const_mul 2)).sub
        (((integrableOn_const measure_Ioc_lt_top.ne).add hdi).const_mul (ε * C))) hgi
      (Eventually.of_forall fun t => hpoint _ (hz _) (hs _))
    have habi : IntegrableOn (fun t : ℝ => c * L (Z t.toNNReal ω) - 2 * Q (Z t.toNNReal ω))
        (Ioc (0 : ℝ) (T : ℝ)) := by
      simpa only [IntegrableOn, Pi.sub_def] using (hli.const_mul c).sub (hqi.const_mul 2)
    have haddi : IntegrableOn (fun t : ℝ => 1 + ∑ i, |laguerreItoDrift n d θ (Z t.toNNReal ω) i|)
        (Ioc (0 : ℝ) (T : ℝ)) := by
      simpa only [Pi.add_def] using (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).add hdi
    simp only [Pi.sub_apply, Pi.add_apply] at hh
    rw [integral_sub habi (haddi.const_mul (ε * C)),
      integral_sub (hli.const_mul c) (hqi.const_mul 2), integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_add (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne) hdi, setIntegral_const,
      Real.volume_real_Ioc_of_le T.coe_nonneg] at hh
    simpa only [sub_zero, smul_eq_mul, one_mul, mul_one, LD, QD, DD, GD] using hh
  have hh := integral_mono_ae
    (((hLi.const_mul c).sub (hQi.const_mul 2)).sub
      (((integrable_const (T : ℝ)).add hDi).const_mul (ε * C))) hGi hpath
  have habi : Integrable (fun ω => c * LD ω - 2 * QD ω) P := by
    simpa only [Pi.sub_def, LD, QD] using (hLi.const_mul c).sub (hQi.const_mul 2)
  have haddi : Integrable (fun ω => (T : ℝ) + DD ω) P := by
    simpa only [Pi.add_def, DD] using (integrable_const (T : ℝ)).add hDi
  simp only [Pi.sub_apply, Pi.add_apply] at hh
  rw [integral_sub habi (haddi.const_mul (ε * C)),
    integral_sub (hLi.const_mul c) (hQi.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_add (integrable_const (T : ℝ)) hDi, integral_const,
    probReal_univ, one_smul] at hh
  linarith only [hh, hGmean]

lemma laguerre_endpoint_limit_expected_rate_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (d θ c ε C A D : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (L Q G : (Fin n → ℝ) → ℝ) (hLc : Continuous L) (hQc : Continuous Q)
    (CL CQ : ℝ) (hLb : ∀ z, (∀ i, 0 ≤ z i) → |L z| ≤ CL)
    (hQb : ∀ z, (∀ i, 0 ≤ z i) → |Q z| ≤ CQ)
    (hpoint : ∀ z, (∀ i, 0 ≤ z i) → Function.Injective z →
      c * L z - 2 * Q z - ε * C * (1 + ∑ i, |laguerreItoDrift n d θ z i|) ≤ G z)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ k t, AEStronglyMeasurable (X k t) P)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ X k t ω i)
    (hXs : ∀ k, ∀ᵐ ω ∂P, ∀ t, Function.Injective (X k t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) (T : ℝ≥0)
    (hD : ∀ k, Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |laguerreItoDrift n d θ (X k t.toNNReal ω) i|) P ∧
        (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
          ∑ i, |laguerreItoDrift n d θ (X k t.toNNReal ω) i|) ∂P) ≤ D)
    (hGpath : ∀ k, ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ => G (X k t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)))
    (hGi : ∀ k, Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), G (X k t.toNNReal ω)) P)
    (hGmean : ∀ k, (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), G (X k t.toNNReal ω)) ∂P) ≤ A) :
    c * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), L (Y t.toNNReal ω)) ∂P) -
      2 * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), Q (Y t.toNNReal ω)) ∂P) ≤
      A + ε * C * ((T : ℝ) + D) := by
  apply le_of_tendsto
    (((laguerre_endpoint_expected_time_integrals_tendsto P n L hLc CL hLb X Y hXm hXc hX hlim T).const_mul c).sub
      ((laguerre_endpoint_expected_time_integrals_tendsto P n Q hQc CQ hQb X Y hXm hXc hX hlim T).const_mul 2))
  exact Eventually.of_forall fun k =>
    (laguerre_endpoint_expected_source_rate_lower P n d θ c ε C A hε hC L Q G hLc hQc CL CQ hLb hQb hpoint
      (X k) (hXm k) (hXc k) (hX k) (hXs k) T (hD k).1 (hGpath k) (hGi k) (hGmean k)).trans
      (by gcongr; exact (hD k).2)

lemma laguerre_endpoint_expected_occupation_zero_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 < c) (K : ℝ)
    (Y : ℝ≥0 → Ω → Fin (r + k) → ℝ) (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i) (T : ℝ≥0)
    (hbound : ∀ ε : ℝ, 0 < ε →
      c * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationLeadingWeight r k ε δ (Y t.toNNReal ω)) ∂P) -
        2 * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationCurvatureWeight r k ε δ (Y t.toNNReal ω)) ∂P) ≤ ε * K) :
    (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0 := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin (r + k)))
  have hL := laguerre_endpoint_expected_time_integrals_filter_tendsto P (r + k)
    (fun ε => endpointOccupationLeadingWeight r k ε δ) (endpointOccupationZeroWeight r k δ)
    (fun ε _ => endpointOccupationLeadingWeight_continuous r k ε δ) N
    (fun ε hε z hz => by rw [abs_of_nonneg (laguerre_endpointOccupationLeadingWeight_bounds r k ε δ hε z hz).1]; exact
      (laguerre_endpointOccupationLeadingWeight_bounds r k ε δ hε z hz).2)
    (fun z hz => laguerre_endpointOccupationLeadingWeight_tendsto r k δ hδ z hz) Y hYm hYc hY T
  have hQ := laguerre_endpoint_expected_time_integrals_filter_tendsto P (r + k)
    (fun ε => endpointOccupationCurvatureWeight r k ε δ) (fun _ => 0)
    (fun ε _ => endpointOccupationCurvatureWeight_continuous r k ε δ) N
    (fun ε hε z hz => by rw [abs_of_nonneg (laguerre_endpointOccupationCurvatureWeight_bounds r k ε δ hε z hz).1]; exact
      (laguerre_endpointOccupationCurvatureWeight_bounds r k ε δ hε z hz).2)
    (fun z hz => laguerre_endpointOccupationCurvatureWeight_tendsto r k δ z hz) Y hYm hYc hY T
  simp only [integral_zero] at hQ
  have hi := le_of_tendsto_of_tendsto ((hL.const_mul c).sub (hQ.const_mul 2))
    (((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const K)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hbound ε hε)
  have hn : 0 ≤ ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P := by
    apply integral_nonneg_of_ae
    exact Eventually.of_forall fun ω => integral_nonneg fun t => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (by split_ifs <;> norm_num) (endpointOccupationExternal_bounds r k δ _).1
  simp only [mul_zero, sub_zero] at hi
  exact le_antisymm (by nlinarith only [hi, hc]) hn


noncomputable def laguerreEndpointItoRate (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ i, vectorPartial f i z * laguerreItoDrift n d θ z i) +
    (1 / 2 : ℝ) * ∑ i, vectorSecondPartial f i i z * laguerreItoDiffusion (z i) ^ 2

lemma laguerreEndpointItoRate_continuous_along {α : Type*} [TopologicalSpace α]
    (n : ℕ) (d θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (X : α → Fin n → ℝ) (hc : Continuous X)
    (hs : ∀ t, Function.Injective (X t)) :
    Continuous (fun t => laguerreEndpointItoRate n d θ f (X t)) := by
  unfold laguerreEndpointItoRate
  exact (continuous_finsetSum _ fun i _ => ((vectorPartial_continuous f hf i).comp hc).mul
    (laguerreItoDrift_continuous_along n d θ X hc hs i)).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((vectorSecondPartial_continuous f hf i i).comp hc).mul
          ((laguerreItoDiffusion_continuous.comp ((continuous_apply i).comp hc)).pow 2)))

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_bounded_test_expected_rate_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P,∀ t,∀ i, 0 ≤ X t ω i)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z i, ‖vectorPartial f i z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z i j, ‖vectorSecondPartial f i j z‖ ≤ (C₂ : ℝ))
    (A : ℝ) (hbound : ∀ z, (∀ i, 0 ≤ z i) → 0 ≤ f z ∧ f z ≤ A)
    (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      laguerreEndpointItoRate n d θ f (X r.toNNReal ω)) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
      laguerreEndpointItoRate n d θ f (X r.toNNReal ω)) ∂P) ≤ A := by
  obtain ⟨I,_hI,hM,_hMc,_hM2,hEq⟩ := laguerre_source_continuous_test_ito_martingale
    n d θ B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep ha hXI f hf C₁ C₂ h₁ h₂ (laguerreEndpointItoRate n d θ f) (fun _ _ _ => rfl)
  let M := finiteItoDriverSum I Finset.univ
  have hMi (t) : Integrable (M t) P := hM.integrable t
  have hMzero : M 0 =ᵐ[P] 0 := by
    filter_upwards [hEq] with ω hω
    have hh := hω 0
    simpa only [sub_self, NNReal.coe_zero, Ioc_self, Measure.restrict_empty,
      integral_zero_measure, add_zero, Pi.zero_apply] using hh.symm
  have hmean : (∫ ω, M T ω ∂P) = 0 := by
    have hh := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le)
      (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hh
    exact hh.symm.trans ((integral_congr_ae hMzero).trans (integral_zero _ _))
  have hfi (t) : Integrable (fun ω => f (X t ω)) P := by
    apply (integrable_const A).mono'
      (hf.continuous.comp_stronglyMeasurable ((hXa t).mono (ℱ.le t))).aestronglyMeasurable
    filter_upwards [hX] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound _ (hω t)).1]
    exact (hbound _ (hω t)).2
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      laguerreEndpointItoRate n d θ f (X r.toNNReal ω)) =ᵐ[P]
      (fun ω => f (X T ω)-f (X 0 ω)-M T ω) := by
    filter_upwards [hEq] with ω hω
    linarith only [hω T]
  have hG := ((hfi T).sub (hfi 0)).sub (hMi T)
  refine ⟨hG.congr heq.symm, ?_⟩
  have hi₁ := integral_sub ((hfi T).sub (hfi 0)) (hMi T)
  have hi₂ := integral_sub (hfi T) (hfi 0)
  simp only [Pi.sub_apply] at hi₁ hi₂
  rw [integral_congr_ae heq, hi₁, hi₂, hmean, sub_zero]
  have hu : (∫ ω, f (X T ω) ∂P) ≤ A := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (hfi T) (integrable_const A)
        (hX.mono fun ω hω => (hbound _ (hω T)).2)
  have hl : 0 ≤ ∫ ω, f (X 0 ω) ∂P := integral_nonneg_of_ae
    (hX.mono fun ω hω => (hbound _ (hω 0)).1)
  linarith


set_option backward.isDefEq.respectTransparency false in
lemma laguerre_actual_source_limit_expected_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (r k : ℕ) (d θ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (B : Fin (r + k) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X W : ℕ → ℝ≥0 → Ω → Fin (r + k) → ℝ) (Y : ℝ≥0 → Ω → Fin (r + k) → ℝ)
    (hXa : ∀ m, StronglyAdapted ℱ (X m))
    (hXc : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t => X m t ω))
    (hXcube : ∀ m, ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ X m t ω i)
    (hXstrict : ∀ m, ∀ᵐ ω ∂P, ∀ t, StrictMono (X m t ω))
    (hWmart : ∀ m i, Martingale (fun t ω => W m t ω i) ℱ P)
    (hWH : ∀ m i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X m t ω i)) T ∧
      (fun ω => W m T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ m, ∀ᵐ ω ∂P, ∀ t i, X m t ω i = X m 0 ω i + W m t ω i +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), laguerreItoDrift (r + k) d θ (X m u.toNNReal ω) i)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω)))
    (A : ℝ≥0 → ℝ)
    (hTrace : ∀ m T, Integrable (fun ω => laguerreTrace (r + k) (X m T ω)) P ∧
      (∫ ω, laguerreTrace (r + k) (X m T ω) ∂P) ≤ A T)
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 < c)
    (F : ℝ → (Fin (r + k) → ℝ) → ℝ)
    (hF : ∀ ε, ContDiff ℝ 2 (F ε))
    (hFcap : ∀ ε, ∃ C₁ C₂ : ℝ≥0,
      (∀ z i, ‖vectorPartial (F ε) i z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z i j, ‖vectorSecondPartial (F ε) i j z‖ ≤ (C₂ : ℝ)))
    (hFbound : ∀ ε, 0 < ε → ∀ z, (∀ i, 0 ≤ z i) →
      0 ≤ F ε z ∧ F ε z ≤ (Fintype.card (Equiv.Perm (Fin (r + k))) : ℝ) * ε)
    (hRate : ∃ C : ℝ≥0, ∀ ε, 0 < ε → ∀ z, (∀ i, 0 ≤ z i) →
      Function.Injective z → c * endpointOccupationLeadingWeight r k ε δ z -
        2 * endpointOccupationCurvatureWeight r k ε δ z -
        ε * (C : ℝ) * (1 + ∑ i, |laguerreItoDrift (r + k) d θ z i|) ≤
          laguerreEndpointItoRate (r + k) d θ (F ε) z)
    (T : ℝ≥0) :
    (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hRate
  let N : ℝ := Fintype.card (Equiv.Perm (Fin (r + k)))
  let D : ℝ := 2 * ((r + k : ℕ) : ℝ) * A T + laguerreUniformDriftConstant (r + k) d θ * T
  have hmeanW (m i S) : (∫ ω, W m S ω i ∂P) = 0 :=
    ito_terminal_characterization_zero_mean (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      (fun t ω => laguerreItoDiffusion (X m t ω i)) (fun t ω => W m t ω i)
      (hWmart m i) (hWH m i) S
  have hD (m) : Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |laguerreItoDrift (r + k) d θ (X m t.toNNReal ω) i|) P ∧
      (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |laguerreItoDrift (r + k) d θ (X m t.toNNReal ω) i|) ∂P) ≤ D := by
    have hh := laguerre_source_uniform_drift_L1 P (r + k) d θ hd hθ (X m) (W m)
      (fun t => ((hXa m t).mono (ℱ.le t)).aestronglyMeasurable)
      (hXc m) (hXcube m) (hXstrict m) (fun i t => (hWmart m i).integrable t)
      (hmeanW m) (hEq m) T (hTrace m T).1
    refine ⟨hh.1, hh.2.trans ?_⟩
    dsimp only [D]
    gcongr
    exact (hTrace m T).2
  have hXm (m t) : AEStronglyMeasurable (X m t) P :=
    ((hXa m t).mono (ℱ.le t)).aestronglyMeasurable
  have ha (m i) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun u : ℝ => laguerreItoDrift (r + k) d θ (X m u.toNNReal ω) i) volume s t := by
    filter_upwards [hXc m, hXstrict m] with ω hc hs s t
    exact ((laguerreItoDrift_continuous_along (r + k) d θ (fun u => X m u ω) hc
      (fun u => (hs u).injective) i).comp continuous_real_toNNReal).intervalIntegrable s t
  have hXI (m i S) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X m t ω i)) S ∧
      (fun ω => X m S ω i - X m 0 ω i -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift (r + k) d θ (X m u.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H, hH, hWH⟩ := hWH m i S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hEq m, hWH] with ω heq hw
    linarith only [heq S i, hw]
  apply laguerre_endpoint_expected_occupation_zero_of_bounds P r k δ hδ c hc (N + (C : ℝ) * ((T : ℝ) + D))
    Y hYm hYc hYcube T
  intro ε hε
  obtain ⟨C₁,C₂,h₁,h₂⟩ := hFcap ε
  have hmean (m) := laguerre_source_bounded_test_expected_rate_bound (r + k) d θ
    B hB ℱ hBa hind hcross hjoint (X m) (hXa m) (hXc m) (hXcube m)
    ((hXstrict m).mono fun _ hs => Eventually.of_forall fun t => (hs t.toNNReal).injective)
    (ha m) (hXI m) (F ε) (hF ε) C₁ C₂ h₁ h₂ (N * ε) (hFbound ε hε) T
  have hpath (m) : ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ =>
      laguerreEndpointItoRate (r + k) d θ (F ε) (X m t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) := by
    filter_upwards [hXc m,hXstrict m] with ω hc hs
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((laguerreEndpointItoRate_continuous_along (r + k) d θ (F ε) (hF ε)
        (fun t => X m t ω) hc (fun t => (hs t).injective)).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hLb : ∀ z, (∀ i, 0 ≤ z i) → |endpointOccupationLeadingWeight r k ε δ z| ≤ N := by
    intro z hz
    rw [abs_of_nonneg (laguerre_endpointOccupationLeadingWeight_bounds r k ε δ hε z hz).1]
    exact (laguerre_endpointOccupationLeadingWeight_bounds r k ε δ hε z hz).2
  have hQb : ∀ z, (∀ i, 0 ≤ z i) → |endpointOccupationCurvatureWeight r k ε δ z| ≤ N := by
    intro z hz
    rw [abs_of_nonneg (laguerre_endpointOccupationCurvatureWeight_bounds r k ε δ hε z hz).1]
    exact (laguerre_endpointOccupationCurvatureWeight_bounds r k ε δ hε z hz).2
  have hh := laguerre_endpoint_limit_expected_rate_bound P (r + k) d θ c ε (C : ℝ) (N * ε) D
    hε.le C.coe_nonneg
    (endpointOccupationLeadingWeight r k ε δ) (endpointOccupationCurvatureWeight r k ε δ)
    (laguerreEndpointItoRate (r + k) d θ (F ε))
    (endpointOccupationLeadingWeight_continuous r k ε δ)
    (endpointOccupationCurvatureWeight_continuous r k ε δ) N N hLb hQb
    (hC ε hε) X Y hXm hXc hXcube
    (fun m => (hXstrict m).mono fun _ hs t => (hs t).injective) hconv T hD hpath
    (fun m => (hmean m).1) (fun m => (hmean m).2)
  convert hh using 1; ring


lemma monotone_noninjective_nonnegative_collision_cases (n : ℕ) (z : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ z i) (hnot : ¬ Function.Injective z) :
    (∃ i j : Fin n, i ≠ j ∧ z i = 0 ∧ z j = 0) ∨
      (∃ i j : Fin n, i ≠ j ∧ z i = z j ∧ 0 < z i) := by
  classical
  obtain ⟨i,j,heq,hne⟩ := Function.not_injective_iff.mp hnot
  by_cases h0 : z i = 0
  · exact Or.inl ⟨i,j,hne,h0,heq.symm.trans h0⟩
  · exact Or.inr ⟨i,j,hne,heq,lt_of_le_of_ne (hn i) (Ne.symm h0)⟩

lemma laguerre_collision_occupation_zero_of_endpoint_and_positive
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hYn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hpositive : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ i j : Fin n, i ≠ j → ¬(Y t.toNNReal ω i = Y t.toNNReal ω j ∧ 0 < Y t.toNNReal ω i))
    (hzero : ∀ (r k : ℕ) (h : r + k = n), 2 ≤ r →
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ¬(endpointClusterSum r (fun i => Y t.toNNReal ω (Fin.cast h i)) = 0 ∧
          ∀ j : Fin k, 0 < Y t.toNNReal ω (Fin.cast h (Fin.natAdd r j)))) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y t.toNNReal ω) := by
  have hzeroall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h =>
    ae_all_iff.mpr fun hr => hzero r k h hr
  filter_upwards [hYn,hYo,hpositive,hzeroall] with ω hn ho hp hz
  have hzall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h =>
    ae_all_iff.mpr fun hr => hz r k h hr
  filter_upwards [hp,hzall] with t hpt hzt
  by_contra hnot
  rcases monotone_noninjective_nonnegative_collision_cases n (Y t.toNNReal ω) (hn _) hnot with h0 | hpos
  · obtain ⟨r,k,h,hr,hS,hext⟩ := monotone_repeated_zero_cluster_occupation_event n
      (Y t.toNNReal ω) (ho _) (hn _) h0
    exact hzt r k h hr ⟨hS,hext⟩
  · obtain ⟨i,j,hij,heq,hp⟩ := hpos
    exact hpt i j hij ⟨heq,hp⟩

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_limit_endpoint_weighted_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (r k : ℕ) (hr : 2 ≤ r) (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1 / 2 : ℝ) ≤ θ)
    (B : Fin (r + k) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X W : ℕ → ℝ≥0 → Ω → Fin (r + k) → ℝ) (Y : ℝ≥0 → Ω → Fin (r + k) → ℝ)
    (hXa : ∀ m, StronglyAdapted ℱ (X m))
    (hXc : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t => X m t ω))
    (hXcube : ∀ m, ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ X m t ω i)
    (hXstrict : ∀ m, ∀ᵐ ω ∂P, ∀ t, StrictMono (X m t ω))
    (hWmart : ∀ m i, Martingale (fun t ω => W m t ω i) ℱ P)
    (hWH : ∀ m i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X m t ω i)) T ∧
      (fun ω => W m T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ m, ∀ᵐ ω ∂P, ∀ t i, X m t ω i = X m 0 ω i + W m t ω i +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), laguerreItoDrift (r + k) d θ (X m u.toNNReal ω) i)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω)))
    (A : ℝ≥0 → ℝ)
    (hTrace : ∀ m T, Integrable (fun ω => laguerreTrace (r + k) (X m T ω)) P ∧
      (∫ ω, laguerreTrace (r + k) (X m T ω) ∂P) ≤ A T)
    : ∀ δ : ℝ, 0 < δ → ∀ T : ℝ≥0,
      (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
        endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0 := by
  intro δ hδ T
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : 0 < laguerreTraceDimension r d θ := by
    unfold laguerreTraceDimension
    exact mul_pos (mul_pos (by linarith only [hθ]) (by linarith only [hrR]))
      (by linarith only [hd,hrR])
  apply laguerre_actual_source_limit_expected_occupation_zero r k d θ hd hθ0
    B hB ℱ hBa hind hcross hjoint X W Y hXa hXc hXcube hXstrict hWmart hWH hEq
    hYm hYc hYcube hconv A hTrace δ hδ (laguerreTraceDimension r d θ) hc
    (fun ε => endpointSymmetricSafeOccupationTest r k ε δ)
    (fun ε => endpointSymmetricSafeOccupationTest_contDiff r k ε δ)
    (fun ε => endpointSymmetricSafeOccupationTest_derivative_bounds r k ε δ hδ)
    (fun ε hε z hz => endpointSymmetricSafeOccupationTest_bounds r k ε hε δ z hz) _ T
  obtain ⟨C,hC⟩ := laguerre_endpointSymmetricOccupationTest_uniform_source_rate_lower r k d θ δ hθ0 hδ
  refine ⟨C,?_⟩
  intro ε hε z hz hinj
  unfold laguerreEndpointItoRate
  rw [endpointSymmetricSafeOccupationTest_source_rate_eq_orthant r k d θ ε δ z hz]
  simpa only [endpointOccupationLeadingWeight,endpointOccupationCurvatureWeight] using hC ε hε z hz hinj


end LaguerreGeneral.Internal
