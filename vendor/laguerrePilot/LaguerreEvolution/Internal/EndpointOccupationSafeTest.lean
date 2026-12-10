module

public import LaguerreEvolution.Internal.LaguerreEndpointTestRateBound
public import LaguerreEvolution.Internal.GlobalC2DerivativeBounds
import Mathlib.Tactic

/-! Safe endpoint occupation tests. Only the scalar cluster profile has compact
support; external-coordinate factors equal one above twice the cutoff. The
actual vector tests and all their jets agree with the old tests on an open
neighborhood of every nonnegative state, including endpoint boundary states. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def endpointOccupationLowCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2*s+2)

noncomputable def endpointOccupationSafeProfile (ε δ s : ℝ) : ℝ :=
  endpointOccupationLowCutoff s * endpointOccupationProfile ε δ s

noncomputable def endpointOccupationSafeProductTest (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) : ℝ :=
  endpointOccupationLowCutoff (endpointClusterSum r z) * endpointOccupationProductTest r k ε δ z

noncomputable def endpointSymmetricSafeOccupationTest (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (r+k)), endpointOccupationSafeProductTest r k ε δ (z ∘ σ)

lemma endpointOccupationLowCutoff_contDiff : ContDiff ℝ 2 endpointOccupationLowCutoff := by
  unfold endpointOccupationLowCutoff
  fun_prop

lemma endpointOccupationLowCutoff_zero (s : ℝ) (hs : s ≤ -1) :
    endpointOccupationLowCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma endpointOccupationLowCutoff_one (s : ℝ) (hs : -(1/2 : ℝ) ≤ s) :
    endpointOccupationLowCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma endpointOccupationSafeProfile_contDiff (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationSafeProfile ε δ) :=
  endpointOccupationLowCutoff_contDiff.mul (endpointOccupationProfile_contDiff ε δ)

lemma endpointOccupationSafeProfile_compactSupport (ε δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (endpointOccupationSafeProfile ε δ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) (δ/2)))
  intro s hs
  by_contra hn
  have hzero : endpointOccupationSafeProfile ε δ s = 0 := by
    by_cases hl : s < -1
    · simp only [endpointOccupationSafeProfile, endpointOccupationLowCutoff_zero s hl.le, zero_mul]
    · have hu : δ/2 < s := by
        by_contra! hh
        exact hn ⟨le_of_not_gt hl,hh⟩
      simp only [endpointOccupationSafeProfile, endpointOccupationProfile,
        endpointOccupationChi_zero δ hδ s hu.le, mul_zero]
  exact hs hzero

lemma endpointOccupationSafeProfile_globalC2Bounded (ε δ : ℝ) (hδ : 0 < δ) :
    GlobalC2Bounded (endpointOccupationSafeProfile ε δ) :=
  globalC2Bounded_scalar_compactSupport _ (endpointOccupationSafeProfile_contDiff ε δ)
    (endpointOccupationSafeProfile_compactSupport ε δ hδ)

lemma endpointOccupationSafeProductTest_eq_profile (r k : ℕ) (ε δ : ℝ) :
    endpointOccupationSafeProductTest r k ε δ = fun z =>
      endpointOccupationSafeProfile ε δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z := by
  funext z
  simp only [endpointOccupationSafeProductTest, endpointOccupationSafeProfile,
    endpointOccupationProductTest, mul_assoc]

lemma endpointOccupationSafeProductTest_contDiff (r k : ℕ) (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationSafeProductTest r k ε δ) :=
  (endpointOccupationLowCutoff_contDiff.comp (endpointClusterSum_contDiff (r+k) r)).mul
    (endpointOccupationProductTest_contDiff r k ε δ)

lemma endpointSymmetricSafeOccupationTest_contDiff (r k : ℕ) (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointSymmetricSafeOccupationTest r k ε δ) := by
  unfold endpointSymmetricSafeOccupationTest
  exact ContDiff.sum fun σ _ => endpoint_C2_comp_perm_contDiff (r+k) _
    (endpointOccupationSafeProductTest_contDiff r k ε δ) σ

lemma endpointSymmetricSafeOccupationTest_perm (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (τ : Equiv.Perm (Fin (r+k))) :
    endpointSymmetricSafeOccupationTest r k ε δ (z ∘ τ) =
      endpointSymmetricSafeOccupationTest r k ε δ z := by
  unfold endpointSymmetricSafeOccupationTest
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rfl)

lemma endpointOccupationSafeProductTest_eventuallyEq_orthant (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    endpointOccupationSafeProductTest r k ε δ =ᶠ[𝓝 z] endpointOccupationProductTest r k ε δ := by
  have hs : -(1/2 : ℝ) < endpointClusterSum r z :=
    lt_of_lt_of_le (by norm_num) (endpointClusterSum_nonneg r z hz)
  have he := (endpointClusterSum_contDiff (r+k) r).continuous.continuousAt.preimage_mem_nhds
    (isOpen_Ioi.mem_nhds hs)
  filter_upwards [he] with w hw
  change endpointOccupationLowCutoff (endpointClusterSum r w) * _ = _
  rw [endpointOccupationLowCutoff_one _ hw.le, one_mul]

lemma endpointSymmetricSafeOccupationTest_eventuallyEq_orthant (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    endpointSymmetricSafeOccupationTest r k ε δ =ᶠ[𝓝 z] endpointSymmetricOccupationTest r k ε δ := by
  classical
  have he (σ : Equiv.Perm (Fin (r+k))) :
      (fun w => endpointOccupationSafeProductTest r k ε δ (w ∘ σ)) =ᶠ[𝓝 z]
        (fun w => endpointOccupationProductTest r k ε δ (w ∘ σ)) :=
    (endpointOccupationSafeProductTest_eventuallyEq_orthant r k ε δ (z ∘ σ)
      (fun i => hz (σ i))).comp_tendsto
      ((continuous_pi fun i => continuous_apply (σ i)).tendsto z)
  filter_upwards [Filter.eventually_all.mpr he] with w hw
  exact Finset.sum_congr rfl (fun σ _ => hw σ)

lemma endpointOccupationSafeProductTest_jets_eq_orthant (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    endpointOccupationSafeProductTest r k ε δ z = endpointOccupationProductTest r k ε δ z ∧
    (∀ i, vectorPartial (endpointOccupationSafeProductTest r k ε δ) i z =
      vectorPartial (endpointOccupationProductTest r k ε δ) i z) ∧
    (∀ i j, vectorSecondPartial (endpointOccupationSafeProductTest r k ε δ) i j z =
      vectorSecondPartial (endpointOccupationProductTest r k ε δ) i j z) := by
  have he := endpointOccupationSafeProductTest_eventuallyEq_orthant r k ε δ z hz
  exact ⟨he.self_of_nhds, fun i => congrArg (fun L => L (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ)),
    fun i j => congrArg (fun L => L (Pi.single i 1) (Pi.single j 1)) ((he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))⟩

lemma endpointSymmetricSafeOccupationTest_jets_eq_orthant (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    endpointSymmetricSafeOccupationTest r k ε δ z = endpointSymmetricOccupationTest r k ε δ z ∧
    (∀ i, vectorPartial (endpointSymmetricSafeOccupationTest r k ε δ) i z =
      vectorPartial (endpointSymmetricOccupationTest r k ε δ) i z) ∧
    (∀ i j, vectorSecondPartial (endpointSymmetricSafeOccupationTest r k ε δ) i j z =
      vectorSecondPartial (endpointSymmetricOccupationTest r k ε δ) i j z) := by
  have he := endpointSymmetricSafeOccupationTest_eventuallyEq_orthant r k ε δ z hz
  exact ⟨he.self_of_nhds, fun i => congrArg (fun L => L (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ)),
    fun i j => congrArg (fun L => L (Pi.single i 1) (Pi.single j 1)) ((he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))⟩

lemma endpointOccupationSafeProductTest_bounds (r k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ endpointOccupationSafeProductTest r k ε δ z ∧ endpointOccupationSafeProductTest r k ε δ z ≤ ε := by
  rw [(endpointOccupationSafeProductTest_jets_eq_orthant r k ε δ z hz).1]
  exact endpointOccupationProductTest_bounds r k ε hε δ z hz

lemma endpointSymmetricSafeOccupationTest_bounds (r k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ endpointSymmetricSafeOccupationTest r k ε δ z ∧
      endpointSymmetricSafeOccupationTest r k ε δ z ≤
        (Fintype.card (Equiv.Perm (Fin (r+k))) : ℝ) * ε := by
  rw [(endpointSymmetricSafeOccupationTest_jets_eq_orthant r k ε δ z hz).1]
  exact endpointSymmetricOccupationTest_bounds r k ε hε δ z hz

lemma endpointOccupationSafeProfile_derivative_bounds (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C₀ C₁ C₂ : ℝ≥0, (∀ s, ‖endpointOccupationSafeProfile ε δ s‖ ≤ (C₀ : ℝ)) ∧
      (∀ s, ‖deriv (endpointOccupationSafeProfile ε δ) s‖ ≤ (C₁ : ℝ)) ∧
      (∀ s, ‖iteratedDeriv 2 (endpointOccupationSafeProfile ε δ) s‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨C,hC⟩ := endpointOccupationSafeProfile_globalC2Bounded ε δ hδ
  refine ⟨C,C,C,?_,?_,?_⟩
  · intro s
    simpa only [norm_iteratedFDeriv_zero] using hC 0 (by decide) s
  · intro s
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] using hC 1 (by decide) s
  · intro s
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC 2 (by decide) s

lemma endpointOccupationPhi_globalC2Bounded (δ : ℝ) (hδ : 0 < δ) :
    GlobalC2Bounded (endpointOccupationPhi δ) := by
  obtain ⟨C₁,C₂,h₁,h₂⟩ := endpointOccupationPhi_derivative_bounds δ hδ
  apply globalC2Bounded_scalar _ 1 C₁ C₂ _ h₁ h₂
  intro s
  simpa only [Real.norm_eq_abs, abs_of_nonneg (endpointOccupationPhi_bounds δ s).1,
    NNReal.coe_one] using (endpointOccupationPhi_bounds δ s).2

lemma endpointOccupationExternal_globalC2Bounded (r k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    GlobalC2Bounded (endpointOccupationExternal r k δ) := by
  unfold endpointOccupationExternal
  apply globalC2Bounded_prod Finset.univ
  · intro j _
    exact (endpointOccupationPhi_contDiff δ).comp
      (contDiff_apply ℝ (fun _ : Fin (r+k) => ℝ) (Fin.natAdd r j))
  · intro j _
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      globalC2Bounded_comp_linear (endpointOccupationPhi δ)
        (endpointOccupationPhi_contDiff δ) (endpointOccupationPhi_globalC2Bounded δ hδ)
        (ContinuousLinearMap.proj (Fin.natAdd r j) : (Fin (r+k) → ℝ) →L[ℝ] ℝ)

lemma endpointOccupationSafeProductTest_globalC2Bounded (r k : ℕ) (ε δ : ℝ) (hδ : 0 < δ) :
    GlobalC2Bounded (endpointOccupationSafeProductTest r k ε δ) := by
  rw [endpointOccupationSafeProductTest_eq_profile]
  apply globalC2Bounded_mul
  · exact (endpointOccupationSafeProfile_contDiff ε δ).comp (endpointClusterSum_contDiff (r+k) r)
  · exact endpointOccupationExternal_contDiff r k δ
  · have hh := globalC2Bounded_comp_linear (endpointOccupationSafeProfile ε δ)
      (endpointOccupationSafeProfile_contDiff ε δ) (endpointOccupationSafeProfile_globalC2Bounded ε δ hδ)
      (endpointClusterSumLinear (r+k) r)
    simpa only [Function.comp_def, endpointClusterSumLinear_apply] using hh
  · exact endpointOccupationExternal_globalC2Bounded r k δ hδ

lemma endpointSymmetricSafeOccupationTest_globalC2Bounded (r k : ℕ) (ε δ : ℝ) (hδ : 0 < δ) :
    GlobalC2Bounded (endpointSymmetricSafeOccupationTest r k ε δ) := by
  unfold endpointSymmetricSafeOccupationTest
  apply globalC2Bounded_sum
  · intro σ
    exact endpoint_C2_comp_perm_contDiff (r+k) _
      (endpointOccupationSafeProductTest_contDiff r k ε δ) σ
  · intro σ
    let L : (Fin (r+k) → ℝ) →L[ℝ] (Fin (r+k) → ℝ) :=
      ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (σ i))
    have hh := globalC2Bounded_comp_linear (endpointOccupationSafeProductTest r k ε δ)
      (endpointOccupationSafeProductTest_contDiff r k ε δ)
      (endpointOccupationSafeProductTest_globalC2Bounded r k ε δ hδ) L
    have hL : (L : (Fin (r+k) → ℝ) → (Fin (r+k) → ℝ)) = fun z => z ∘ σ := by
      funext z i
      simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Function.comp_apply]
    change GlobalC2Bounded (endpointOccupationSafeProductTest r k ε δ ∘
      (L : (Fin (r+k) → ℝ) → (Fin (r+k) → ℝ))) at hh
    rw [hL] at hh
    exact hh

lemma endpointOccupationSafeProductTest_derivative_bounds (r k : ℕ) (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ z i, ‖vectorPartial (endpointOccupationSafeProductTest r k ε δ) i z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z i j, ‖vectorSecondPartial (endpointOccupationSafeProductTest r k ε δ) i j z‖ ≤ (C₂ : ℝ)) :=
  globalC2Bounded_vector_derivative_bounds (r+k) _
    (endpointOccupationSafeProductTest_globalC2Bounded r k ε δ hδ)

lemma endpointSymmetricSafeOccupationTest_derivative_bounds (r k : ℕ) (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ z i, ‖vectorPartial (endpointSymmetricSafeOccupationTest r k ε δ) i z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z i j, ‖vectorSecondPartial (endpointSymmetricSafeOccupationTest r k ε δ) i j z‖ ≤ (C₂ : ℝ)) :=
  globalC2Bounded_vector_derivative_bounds (r+k) _
    (endpointSymmetricSafeOccupationTest_globalC2Bounded r k ε δ hδ)

lemma endpointOccupationSafeProductTest_source_rate_eq_orthant (r k : ℕ) (d θ ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ((∑ i, vectorPartial (endpointOccupationSafeProductTest r k ε δ) i z *
        laguerreItoDrift (r+k) d θ z i) +
      (1/2 : ℝ) * ∑ i, vectorSecondPartial (endpointOccupationSafeProductTest r k ε δ) i i z *
        laguerreItoDiffusion (z i)^2) =
    ((∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z *
        laguerreItoDrift (r+k) d θ z i) +
      (1/2 : ℝ) * ∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
        laguerreItoDiffusion (z i)^2) := by
  obtain ⟨_,h₁,h₂⟩ := endpointOccupationSafeProductTest_jets_eq_orthant r k ε δ z hz
  simp only [h₁,h₂]

lemma endpointSymmetricSafeOccupationTest_source_rate_eq_orthant (r k : ℕ) (d θ ε δ : ℝ)
    (z : Fin (r+k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ((∑ i, vectorPartial (endpointSymmetricSafeOccupationTest r k ε δ) i z *
        laguerreItoDrift (r+k) d θ z i) +
      (1/2 : ℝ) * ∑ i, vectorSecondPartial (endpointSymmetricSafeOccupationTest r k ε δ) i i z *
        laguerreItoDiffusion (z i)^2) =
    ((∑ i, vectorPartial (endpointSymmetricOccupationTest r k ε δ) i z *
        laguerreItoDrift (r+k) d θ z i) +
      (1/2 : ℝ) * ∑ i, vectorSecondPartial (endpointSymmetricOccupationTest r k ε δ) i i z *
        laguerreItoDiffusion (z i)^2) := by
  obtain ⟨_,h₁,h₂⟩ := endpointSymmetricSafeOccupationTest_jets_eq_orthant r k ε δ z hz
  simp only [h₁,h₂]

end LaguerreGeneral.Internal
