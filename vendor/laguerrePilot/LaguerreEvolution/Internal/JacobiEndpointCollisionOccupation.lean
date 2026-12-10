module

public import LaguerreEvolution.Internal.JacobiSymmetricTestLimit
public import LaguerreEvolution.Internal.JacobiEndpointTestRateBound
public import LaguerreEvolution.Internal.JacobiInteriorCollisionOccupation
public import LaguerreEvolution.Internal.JacobiTestExpectation
public import LaguerreEvolution.Internal.JacobiEndpointReflectedTestRate
import Mathlib.Tactic

/-! Endpoint occupation estimates for a fixed source family and a fixed path limit.
No coordinate SDE is postulated for the limit. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma endpoint_bounded_path_time_integral_norm
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (C : ℝ)
    (hg : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, |g z| ≤ C)
    (Z : ℝ≥0 → Ω → Fin n → ℝ)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (0 : Fin n → ℝ) 1) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ‖∫ t in Ioc (0 : ℝ) (T : ℝ), g (Z t.toNNReal ω)‖ ≤ C * T := by
  filter_upwards [hZ] with ω hz
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
    (f := fun t : ℝ => g (Z t.toNNReal ω))
    (Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hg _ (hz _)))
  simpa only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal T.coe_nonneg] using hh

lemma endpoint_bounded_path_time_integral_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgc : Continuous g) (C : ℝ)
    (hg : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, |g z| ≤ C)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (0 : Fin n → ℝ) 1) (T : ℝ≥0) :
    Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), g (Z t.toNNReal ω)) P := by
  apply (integrable_const (C * (T : ℝ))).mono'
    (continuous_process_time_integral_aestronglyMeasurable P (fun t ω => g (Z t ω))
      (fun t => hgc.comp_aestronglyMeasurable (hZm t))
      (hZc.mono fun _ hc => hgc.comp hc) T)
  exact endpoint_bounded_path_time_integral_norm P n g C hg Z hZ T

lemma endpoint_expected_time_integrals_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgc : Continuous g) (C : ℝ)
    (hg : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, |g z| ≤ C)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ k t, AEStronglyMeasurable (X k t) P)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) (T : ℝ≥0) :
    Tendsto (fun k => ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (X k t.toNNReal ω)) ∂P)
      atTop (𝓝 (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (Y t.toNNReal ω)) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C * (T : ℝ))
    (fun k => (endpoint_bounded_path_time_integral_integrable P n g hgc C hg (X k)
      (hXm k) (hXc k) (hX k) T).aestronglyMeasurable) (integrable_const _)
  · exact fun k => endpoint_bounded_path_time_integral_norm P n g C hg (X k) (hX k) T
  · exact (compact_cube_drift_integrals_tendsto n g hgc C hg X Y hXc hX hlim).mono
      (fun _ h => h T)

noncomputable def endpointOccupationLeadingWeight (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (r + k)),
    deriv (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ)) *
      endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) *
        endpointOccupationExternal r k δ (z ∘ σ)

noncomputable def endpointOccupationCurvatureWeight (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (r + k)),
    |endpointClusterSum r (z ∘ σ) *
      iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) *
          endpointOccupationExternal r k δ (z ∘ σ)

noncomputable def endpointOccupationZeroWeight (r k : ℕ) (δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (r + k)),
    (if endpointClusterSum r (z ∘ σ) = 0 then (1 : ℝ) else 0) *
      endpointOccupationExternal r k δ (z ∘ σ)

lemma endpointOccupationLeadingWeight_continuous (r k : ℕ) (ε δ : ℝ) :
    Continuous (endpointOccupationLeadingWeight r k ε δ) := by
  unfold endpointOccupationLeadingWeight
  apply continuous_finsetSum
  intro σ _
  have hS : Continuous (fun z : Fin (r + k) → ℝ => endpointClusterSum r (z ∘ σ)) :=
    (endpointClusterSum_contDiff (r + k) r).continuous.comp
      (continuous_pi (fun i => continuous_apply (σ i)))
  exact (((endpointOccupationPsi_contDiff ε).continuous_deriv (by norm_num)).comp hS).mul
    ((endpointOccupationChi_contDiff δ).continuous.comp hS) |>.mul
      ((endpointOccupationExternal_contDiff r k δ).continuous.comp
        (continuous_pi (fun i => continuous_apply (σ i))))

lemma endpointOccupationCurvatureWeight_continuous (r k : ℕ) (ε δ : ℝ) :
    Continuous (endpointOccupationCurvatureWeight r k ε δ) := by
  unfold endpointOccupationCurvatureWeight
  apply continuous_finsetSum
  intro σ _
  have hS : Continuous (fun z : Fin (r + k) → ℝ => endpointClusterSum r (z ∘ σ)) :=
    (endpointClusterSum_contDiff (r + k) r).continuous.comp
      (continuous_pi (fun i => continuous_apply (σ i)))
  exact ((hS.mul (((endpointOccupationPsi_contDiff ε).continuous_iteratedDeriv' 2).comp hS)).abs.mul
    ((endpointOccupationChi_contDiff δ).continuous.comp hS)).mul
      ((endpointOccupationExternal_contDiff r k δ).continuous.comp
        (continuous_pi (fun i => continuous_apply (σ i))))

lemma endpointOccupationLeadingWeight_bounds (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (z : Fin (r + k) → ℝ) (hz : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    0 ≤ endpointOccupationLeadingWeight r k ε δ z ∧
      endpointOccupationLeadingWeight r k ε δ z ≤ Fintype.card (Equiv.Perm (Fin (r + k))) := by
  have hh (σ : Equiv.Perm (Fin (r + k))) :=
    endpointOccupationPsi_deriv_bounds ε hε (endpointClusterSum r (z ∘ σ))
      (endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz.1 (σ i)))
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

lemma endpointOccupationCurvatureWeight_bounds (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (z : Fin (r + k) → ℝ) (hz : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    0 ≤ endpointOccupationCurvatureWeight r k ε δ z ∧
      endpointOccupationCurvatureWeight r k ε δ z ≤ Fintype.card (Equiv.Perm (Fin (r + k))) := by
  have hp (σ : Equiv.Perm (Fin (r + k))) :
      0 ≤ |endpointClusterSum r (z ∘ σ) * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ) ∧
      |endpointClusterSum r (z ∘ σ) * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
        endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ) ≤ 1 := by
    have h := endpointOccupationPsi_curvature_bound ε hε (endpointClusterSum r (z ∘ σ))
      (endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz.1 (σ i)))
    obtain ⟨hχ0, hχ1⟩ := endpointOccupationChi_bounds δ (endpointClusterSum r (z ∘ σ))
    obtain ⟨hE0, hE1⟩ := endpointOccupationExternal_bounds r k δ (z ∘ σ)
    exact ⟨mul_nonneg (mul_nonneg (abs_nonneg _) hχ0) hE0,
      (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hχ0) hE1).trans
        ((mul_le_of_le_one_right (abs_nonneg _) hχ1).trans h)⟩
  exact ⟨Finset.sum_nonneg (fun σ _ => (hp σ).1), by
    simpa only [endpointOccupationCurvatureWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (r + k))))) (fun σ _ => (hp σ).2)⟩

lemma endpointOccupationLeadingWeight_tendsto (r k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin (r + k) → ℝ) (hz : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    Tendsto (fun ε : ℝ => endpointOccupationLeadingWeight r k ε δ z) (𝓝[>] 0)
      (𝓝 (endpointOccupationZeroWeight r k δ z)) := by
  unfold endpointOccupationLeadingWeight endpointOccupationZeroWeight
  apply tendsto_finsetSum
  intro σ _
  have hs := endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz.1 (σ i))
  have hh := ((endpointOccupationPsi_deriv_tendsto (endpointClusterSum r (z ∘ σ)) hs).mul_const
    (endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)))).mul_const
      (endpointOccupationExternal r k δ (z ∘ σ))
  by_cases h0 : endpointClusterSum r (z ∘ σ) = 0
  · simpa only [h0, ite_true, mul_one, endpointOccupationChi_one δ hδ 0 (by positivity)] using hh
  · simpa only [ite_eq_right h0, zero_mul] using hh

lemma endpointOccupationCurvatureWeight_tendsto (r k : ℕ) (δ : ℝ)
    (z : Fin (r + k) → ℝ) (hz : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    Tendsto (fun ε : ℝ => endpointOccupationCurvatureWeight r k ε δ z) (𝓝[>] 0) (𝓝 0) := by
  unfold endpointOccupationCurvatureWeight
  have hh := tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (r + k)))) (fun σ _ =>
    (((endpointOccupationPsi_curvature_tendsto (endpointClusterSum r (z ∘ σ))
      (endpointClusterSum_nonneg r (z ∘ σ) (fun i => hz.1 (σ i)))).abs.mul_const
        (endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)))).mul_const
          (endpointOccupationExternal r k δ (z ∘ σ))))
  simpa only [abs_zero, zero_mul, Finset.sum_const_zero] using hh

lemma endpoint_expected_time_integrals_filter_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : ℝ → (Fin n → ℝ) → ℝ) (g₀ : (Fin n → ℝ) → ℝ)
    (hgc : ∀ ε : ℝ, 0 < ε → Continuous (g ε)) (C : ℝ)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ z ∈ Icc (0 : Fin n → ℝ) 1, |g ε z| ≤ C)
    (hpoint : ∀ z ∈ Icc (0 : Fin n → ℝ) 1,
      Tendsto (fun ε : ℝ => g ε z) (𝓝[>] 0) (𝓝 (g₀ z)))
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (0 : Fin n → ℝ) 1) (T : ℝ≥0) :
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
    exact (endpoint_bounded_path_time_integral_integrable P n (g ε) (hgc ε hε) C
      (hg ε hε) Z hZm hZc hZ T).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact endpoint_bounded_path_time_integral_norm P n (g ε) C (hg ε hε) Z hZ T
  · exact integrable_const _
  · exact hinner

lemma endpoint_continuous_path_time_integral_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgc : Continuous g)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (0 : Fin n → ℝ) 1) (T : ℝ≥0) :
    Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), g (Z t.toNNReal ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).exists_bound_of_continuousOn
    hgc.continuousOn
  exact endpoint_bounded_path_time_integral_integrable P n g hgc C
    (fun z hz => by simpa only [Real.norm_eq_abs] using hC z hz) Z hZm hZc hZ T

set_option backward.isDefEq.respectTransparency false in
lemma endpoint_expected_source_rate_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (a b θ c ε C A : ℝ) (_hε : 0 ≤ ε) (_hC : 0 ≤ C)
    (L Q G : (Fin n → ℝ) → ℝ) (hLc : Continuous L) (hQc : Continuous Q) (hGc : Continuous G)
    (hpoint : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, Function.Injective z →
      c * L z - 2 * Q z - ε * C * (1 + ∑ i, |jacobiItoDrift n a b θ z i|) ≤ G z)
    (Z : ℝ≥0 → Ω → Fin n → ℝ) (hZm : ∀ t, AEStronglyMeasurable (Z t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hZs : ∀ᵐ ω ∂P, ∀ t, Function.Injective (Z t ω)) (T : ℝ≥0)
    (hDi : Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |jacobiItoDrift n a b θ (Z t.toNNReal ω) i|) P)
    (hGmean : (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), G (Z t.toNNReal ω)) ∂P) ≤ A) :
    c * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), L (Z t.toNNReal ω)) ∂P) -
      2 * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), Q (Z t.toNNReal ω)) ∂P) ≤
      A + ε * C * ((T : ℝ) + ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, |jacobiItoDrift n a b θ (Z t.toNNReal ω) i|) ∂P) := by
  have hLi := endpoint_continuous_path_time_integral_integrable P n L hLc Z hZm hZc hZ T
  have hQi := endpoint_continuous_path_time_integral_integrable P n Q hQc Z hZm hZc hZ T
  have hGi := endpoint_continuous_path_time_integral_integrable P n G hGc Z hZm hZc hZ T
  let LD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), L (Z t.toNNReal ω)
  let QD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), Q (Z t.toNNReal ω)
  let DD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), ∑ i, |jacobiItoDrift n a b θ (Z t.toNNReal ω) i|
  let GD := fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ), G (Z t.toNNReal ω)
  have hpath : ∀ᵐ ω ∂P, c * LD ω - 2 * QD ω - ε * C * ((T : ℝ) + DD ω) ≤ GD ω := by
    filter_upwards [hZc, hZ, hZs] with ω hc hz hs
    have hli : IntegrableOn (fun t : ℝ => L (Z t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hLc.comp hc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
    have hqi : IntegrableOn (fun t : ℝ => Q (Z t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hQc.comp hc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
    have hgi : IntegrableOn (fun t : ℝ => G (Z t.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hGc.comp hc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
    have hdi : IntegrableOn (fun t : ℝ => ∑ i, |jacobiItoDrift n a b θ (Z t.toNNReal ω) i|)
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply integrable_finsetSum
      intro i _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((((jacobiItoDrift_continuous_along n a b θ (fun t => Z t ω) hc hs i).abs).comp continuous_real_toNNReal).intervalIntegrable 0 T)
    have hh := integral_mono_ae
      (((hli.const_mul c).sub (hqi.const_mul 2)).sub
        (((integrableOn_const measure_Ioc_lt_top.ne).add hdi).const_mul (ε * C))) hgi
      (Eventually.of_forall fun t => hpoint _ (hz _) (hs _))
    have habi : IntegrableOn (fun t : ℝ => c * L (Z t.toNNReal ω) - 2 * Q (Z t.toNNReal ω))
        (Ioc (0 : ℝ) (T : ℝ)) := by
      simpa only [IntegrableOn, Pi.sub_def] using (hli.const_mul c).sub (hqi.const_mul 2)
    have haddi : IntegrableOn (fun t : ℝ => 1 + ∑ i, |jacobiItoDrift n a b θ (Z t.toNNReal ω) i|)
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

lemma endpoint_expected_continuous_time_integrals_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgc : Continuous g)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ k t, AEStronglyMeasurable (X k t) P)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) (T : ℝ≥0) :
    Tendsto (fun k => ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (X k t.toNNReal ω)) ∂P)
      atTop (𝓝 (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (Y t.toNNReal ω)) ∂P)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).exists_bound_of_continuousOn
    hgc.continuousOn
  exact endpoint_expected_time_integrals_tendsto P n g hgc C
    (fun z hz => by simpa only [Real.norm_eq_abs] using hC z hz) X Y hXm hXc hX hlim T

lemma endpoint_limit_expected_rate_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (a b θ c ε C A D : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (L Q G : (Fin n → ℝ) → ℝ) (hLc : Continuous L) (hQc : Continuous Q) (hGc : Continuous G)
    (hpoint : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, Function.Injective z →
      c * L z - 2 * Q z - ε * C * (1 + ∑ i, |jacobiItoDrift n a b θ z i|) ≤ G z)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ k t, AEStronglyMeasurable (X k t) P)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXs : ∀ k, ∀ᵐ ω ∂P, ∀ t, Function.Injective (X k t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) (T : ℝ≥0)
    (hD : ∀ k, Integrable (fun ω => ∫ t in Ioc (0 : ℝ) (T : ℝ),
      ∑ i, |jacobiItoDrift n a b θ (X k t.toNNReal ω) i|) P ∧
        (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
          ∑ i, |jacobiItoDrift n a b θ (X k t.toNNReal ω) i|) ∂P) ≤ D)
    (hGmean : ∀ k, (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), G (X k t.toNNReal ω)) ∂P) ≤ A) :
    c * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), L (Y t.toNNReal ω)) ∂P) -
      2 * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), Q (Y t.toNNReal ω)) ∂P) ≤
      A + ε * C * ((T : ℝ) + D) := by
  apply le_of_tendsto
    (((endpoint_expected_continuous_time_integrals_tendsto P n L hLc X Y hXm hXc hX hlim T).const_mul c).sub
      ((endpoint_expected_continuous_time_integrals_tendsto P n Q hQc X Y hXm hXc hX hlim T).const_mul 2))
  exact Eventually.of_forall fun k =>
    (endpoint_expected_source_rate_lower P n a b θ c ε C A hε hC L Q G hLc hQc hGc hpoint
      (X k) (hXm k) (hXc k) (hX k) (hXs k) T (hD k).1 (hGmean k)).trans
      (by gcongr; exact (hD k).2)

lemma endpoint_expected_occupation_zero_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 < c) (K : ℝ)
    (Y : ℝ≥0 → Ω → Fin (r + k) → ℝ) (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin (r + k) → ℝ) 1) (T : ℝ≥0)
    (hbound : ∀ ε : ℝ, 0 < ε →
      c * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationLeadingWeight r k ε δ (Y t.toNNReal ω)) ∂P) -
        2 * (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationCurvatureWeight r k ε δ (Y t.toNNReal ω)) ∂P) ≤ ε * K) :
    (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0 := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin (r + k)))
  have hL := endpoint_expected_time_integrals_filter_tendsto P (r + k)
    (fun ε => endpointOccupationLeadingWeight r k ε δ) (endpointOccupationZeroWeight r k δ)
    (fun ε _ => endpointOccupationLeadingWeight_continuous r k ε δ) N
    (fun ε hε z hz => by rw [abs_of_nonneg (endpointOccupationLeadingWeight_bounds r k ε δ hε z hz).1]; exact
      (endpointOccupationLeadingWeight_bounds r k ε δ hε z hz).2)
    (fun z hz => endpointOccupationLeadingWeight_tendsto r k δ hδ z hz) Y hYm hYc hY T
  have hQ := endpoint_expected_time_integrals_filter_tendsto P (r + k)
    (fun ε => endpointOccupationCurvatureWeight r k ε δ) (fun _ => 0)
    (fun ε _ => endpointOccupationCurvatureWeight_continuous r k ε δ) N
    (fun ε hε z hz => by rw [abs_of_nonneg (endpointOccupationCurvatureWeight_bounds r k ε δ hε z hz).1]; exact
      (endpointOccupationCurvatureWeight_bounds r k ε δ hε z hz).2)
    (fun z hz => endpointOccupationCurvatureWeight_tendsto r k δ z hz) Y hYm hYc hY T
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

set_option backward.isDefEq.respectTransparency false in
lemma endpoint_actual_source_limit_expected_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (r k : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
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
    (hXcube : ∀ m, ∀ᵐ ω ∂P, ∀ t, X m t ω ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hXstrict : ∀ m, ∀ᵐ ω ∂P, ∀ t, StrictMono (X m t ω))
    (hWmart : ∀ m i, Martingale (fun t ω => W m t ω i) ℱ P)
    (hWH : ∀ m i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X m t ω i)) T ∧
      (fun ω => W m T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ m, ∀ᵐ ω ∂P, ∀ t i, X m t ω i = X m 0 ω i + W m t ω i +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift (r + k) a b θ (X m u.toNNReal ω) i)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω)))
    (U : (Fin (r + k) → ℝ) → (Fin (r + k) → ℝ)) (hUc : Continuous U)
    (hUcube : ∀ z ∈ Icc (0 : Fin (r + k) → ℝ) 1, U z ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 < c)
    (F : ℝ → (Fin (r + k) → ℝ) → ℝ)
    (hF : ∀ ε, ContDiff ℝ 2 (F ε))
    (hFsym : ∀ ε (σ : Equiv.Perm (Fin (r + k))) z, F ε (z ∘ σ) = F ε z)
    (hFbound : ∀ ε, 0 < ε → ∀ z ∈ Icc (0 : Fin (r + k) → ℝ) 1,
      0 ≤ F ε z ∧ F ε z ≤ (Fintype.card (Equiv.Perm (Fin (r + k))) : ℝ) * ε)
    (hRate : ∃ C : ℝ≥0, ∀ ε, 0 < ε → ∀ z ∈ Icc (0 : Fin (r + k) → ℝ) 1,
      Function.Injective z → c * endpointOccupationLeadingWeight r k ε δ (U z) -
        2 * endpointOccupationCurvatureWeight r k ε δ (U z) -
        ε * (C : ℝ) * (1 + ∑ i, |jacobiItoDrift (r + k) a b θ z i|) ≤
          symmetricJacobiGeneratorExtension (r + k) a b θ (F ε) z)
    (T : ℝ≥0) :
    (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (U (Y t.toNNReal ω))) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hRate
  let N : ℝ := Fintype.card (Equiv.Perm (Fin (r + k)))
  let D : ℝ := 2 * (∑ i : Fin (r + k), jacobiTraceWeight i) + jacobiUniformDriftConstant (r + k) a b θ * T
  have hD (m) := jacobi_actual_source_uniform_drift_L1 (r + k) B hB ℱ hBa hind a b θ hθ
    (X m) (W m) (hXa m) (hXc m) (hXcube m) (hXstrict m) (hWmart m) (hWH m) (hEq m) T
  have hXm (m t) : AEStronglyMeasurable (X m t) P :=
    ((hXa m t).mono (ℱ.le t)).aestronglyMeasurable
  have ha (m i) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun u : ℝ => jacobiItoDrift (r + k) a b θ (X m u.toNNReal ω) i) volume s t := by
    filter_upwards [hXc m, hXstrict m] with ω hc hs s t
    exact ((jacobiItoDrift_continuous_along (r + k) a b θ (fun u => X m u ω) hc
      (fun u => (hs u).injective) i).comp continuous_real_toNNReal).intervalIntegrable s t
  have hXI (m i S) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X m t ω i)) S ∧
      (fun ω => X m S ω i - X m 0 ω i -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift (r + k) a b θ (X m u.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H, hH, hWH⟩ := hWH m i S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hEq m, hWH] with ω heq hw
    linarith only [heq S i, hw]
  apply endpoint_expected_occupation_zero_of_bounds P r k δ hδ c hc (N + (C : ℝ) * ((T : ℝ) + D))
    (fun t ω => U (Y t ω)) (fun t => hUc.comp_aestronglyMeasurable (hYm t))
    (hYc.mono fun _ hy => hUc.comp hy) (hYcube.mono fun _ hy t => hUcube _ (hy t)) T
  intro ε hε
  have hmean (m) := (jacobi_source_symmetric_test_expected_generator_bound (r + k) a b θ
    B hB ℱ hBa hind hcross hjoint (X m) (hXa m) (hXc m) (hXcube m)
    ((hXstrict m).mono fun _ hs => Eventually.of_forall fun t => (hs t.toNNReal).injective)
    (ha m) (hXI m) (F ε) (hF ε) (hFsym ε) (N * ε) (hFbound ε hε) T).2
  have hh := endpoint_limit_expected_rate_bound P (r + k) a b θ c ε (C : ℝ) (N * ε) D
    hε.le C.coe_nonneg
    (fun z => endpointOccupationLeadingWeight r k ε δ (U z))
    (fun z => endpointOccupationCurvatureWeight r k ε δ (U z))
    (symmetricJacobiGeneratorExtension (r + k) a b θ (F ε))
    ((endpointOccupationLeadingWeight_continuous r k ε δ).comp hUc)
    ((endpointOccupationCurvatureWeight_continuous r k ε δ).comp hUc)
    (symmetricJacobiGeneratorExtension_continuous (r + k) a b θ (F ε) (hF ε))
    (hC ε hε) X Y hXm hXc hXcube
    (fun m => (hXstrict m).mono fun _ hs t => (hs t).injective) hconv T hD hmean
  convert hh using 1; ring

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_limit_endpoint_weighted_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (r k : ℕ) (hr : 2 ≤ r) (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1 / 2 : ℝ) ≤ θ)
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
    (hXcube : ∀ m, ∀ᵐ ω ∂P, ∀ t, X m t ω ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hXstrict : ∀ m, ∀ᵐ ω ∂P, ∀ t, StrictMono (X m t ω))
    (hWmart : ∀ m i, Martingale (fun t ω => W m t ω i) ℱ P)
    (hWH : ∀ m i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X m t ω i)) T ∧
      (fun ω => W m T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ m, ∀ᵐ ω ∂P, ∀ t i, X m t ω i = X m 0 ω i + W m t ω i +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift (r + k) a b θ (X m u.toNNReal ω) i)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω)))
    : ∀ δ : ℝ, 0 < δ → ∀ T : ℝ≥0,
      (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0 ∧
      (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ),
        endpointOccupationZeroWeight r k δ (jacobiCubeComplement (r + k) (Y t.toNNReal ω))) ∂P) = 0 := by
  intro δ hδ T
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith only [hrR]
  have hθpos : 0 < θ := by linarith only [hθ]
  have hca : 0 < 2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hθpos) hr0) (by linarith only [ha, hrR])
  have hcb : 0 < 2 * θ * (r : ℝ) * (b + (r : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hθpos) hr0) (by linarith only [hb, hrR])
  constructor
  · exact endpoint_actual_source_limit_expected_occupation_zero r k a b θ hθ0 B hB ℱ hBa hind hcross hjoint
      X W Y hXa hXc hXcube hXstrict hWmart hWH hEq hYm hYc hYcube hconv
      id continuous_id (fun _ hz => hz) δ hδ (2 * θ * r * (a + r - 1)) hca
      (fun ε => endpointSymmetricOccupationTest r k ε δ)
      (fun ε => endpointSymmetricOccupationTest_contDiff r k ε δ)
      (fun ε σ z => endpointSymmetricOccupationTest_perm r k ε δ z σ)
      (fun ε hε z hz => endpointSymmetricOccupationTest_bounds r k ε hε δ z hz.1)
      (by simpa only [endpointOccupationLeadingWeight, endpointOccupationCurvatureWeight, id_eq] using
        endpointSymmetricOccupationTest_uniform_generator_lower r k a b θ δ hθ0 hδ) T
  · exact endpoint_actual_source_limit_expected_occupation_zero r k a b θ hθ0 B hB ℱ hBa hind hcross hjoint
      X W Y hXa hXc hXcube hXstrict hWmart hWH hEq hYm hYc hYcube hconv
      (jacobiCubeComplement (r + k)) (jacobiCubeComplement_contDiff (r + k)).continuous
      (jacobiCubeComplement_cube (r + k)) δ hδ (2 * θ * r * (b + r - 1)) hcb
      (fun ε => endpointReflectedSymmetricOccupationTest r k ε δ)
      (fun ε => endpointReflectedSymmetricOccupationTest_contDiff r k ε δ)
      (fun ε => endpointReflectedSymmetricOccupationTest_perm r k ε δ)
      (fun ε hε z hz => endpointReflectedSymmetricOccupationTest_bounds r k ε hε δ z hz)
      (by simpa only [endpointOccupationLeadingWeight, endpointOccupationCurvatureWeight] using
        endpointReflectedSymmetricOccupationTest_uniform_generator_lower r k a b θ δ hθ0 hδ) T

end LaguerreGeneral.Internal
