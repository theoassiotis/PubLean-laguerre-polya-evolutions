module

public import LaguerreEvolution.Internal.EndpointOccupationTest
public import LaguerreEvolution.Internal.PolynomialFrechetCalculus
import Mathlib.Tactic

/-! Actual derivatives of the endpoint occupation vector test. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def endpointOccupationProfile (ε δ s : ℝ) : ℝ :=
  endpointOccupationPsi ε s * endpointOccupationChi δ s

lemma endpointOccupationProfile_contDiff (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationProfile ε δ) :=
  (endpointOccupationPsi_contDiff ε).mul (endpointOccupationChi_contDiff δ)

lemma endpointOccupationProfile_deriv (ε : ℝ) (hε : ε ≠ 0) (δ s : ℝ) :
    deriv (endpointOccupationProfile ε δ) s =
      Real.exp (-s / ε) * endpointOccupationChi δ s +
        endpointOccupationPsi ε s * deriv (endpointOccupationChi δ) s := by
  exact ((endpointOccupationPsi_hasDerivAt ε hε s).mul
    (((endpointOccupationChi_contDiff δ).differentiable (by norm_num) s).hasDerivAt)).deriv

lemma endpointOccupationProfile_iteratedDeriv_two (ε : ℝ) (hε : ε ≠ 0) (δ s : ℝ) :
    iteratedDeriv 2 (endpointOccupationProfile ε δ) s =
      (-(1 / ε) * Real.exp (-s / ε)) * endpointOccupationChi δ s +
      2 * Real.exp (-s / ε) * deriv (endpointOccupationChi δ) s +
      endpointOccupationPsi ε s * iteratedDeriv 2 (endpointOccupationChi δ) s := by
  have hχ (x : ℝ) :=
    ((endpointOccupationChi_contDiff δ).differentiable (by norm_num) x).hasDerivAt
  have hχ' (x : ℝ) : HasDerivAt (deriv (endpointOccupationChi δ))
      (iteratedDeriv 2 (endpointOccupationChi δ) x) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((endpointOccupationChi_contDiff δ).differentiable_deriv_two x).hasDerivAt
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x / ε))
      (-(1 / ε) * Real.exp (-s / ε)) s := by
    have hh : deriv (endpointOccupationPsi ε) = fun x => Real.exp (-x / ε) :=
      funext (endpointOccupationPsi_deriv ε hε)
    rw [← hh]
    exact endpointOccupationPsi_deriv_hasDerivAt ε hε s
  have hh : deriv (endpointOccupationProfile ε δ) = fun x =>
      Real.exp (-x / ε) * endpointOccupationChi δ x +
      endpointOccupationPsi ε x * deriv (endpointOccupationChi δ) x := by
    funext x
    exact endpointOccupationProfile_deriv ε hε δ x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hh]
  convert ((he.mul (hχ s)).add
    ((endpointOccupationPsi_hasDerivAt ε hε s).mul (hχ' s))).deriv using 1; ring

/-- The continuous linear map underlying the literal cluster sum. -/
noncomputable def endpointClusterSumLinear (n r : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), ContinuousLinearMap.proj i

lemma endpointClusterSumLinear_apply (n r : ℕ) (z : Fin n → ℝ) :
    endpointClusterSumLinear n r z = endpointClusterSum r z := by
  simp only [endpointClusterSumLinear, sum_apply,
    ContinuousLinearMap.proj_apply, endpointClusterSum]

lemma endpointClusterSumLinear_single (n r : ℕ) (i : Fin n) :
    endpointClusterSumLinear n r (Pi.single i 1) = if i.val < r then 1 else 0 := by
  classical
  rw [endpointClusterSumLinear_apply]
  unfold endpointClusterSum
  simp only [Pi.single_apply]
  simp [Finset.mem_filter]

lemma endpointOccupationTest_eq_profile {n : ℕ} (r : ℕ) (ε δ : ℝ) (z : Fin n → ℝ) :
    endpointOccupationTest r ε δ z = endpointOccupationProfile ε δ (endpointClusterSum r z) *
      (if hr : r < n then endpointOccupationPhi δ (z ⟨r, hr⟩) else 1) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma endpointOccupationTest_hasFDerivAt_next (n r : ℕ) (hr : r < n) (ε δ : ℝ)
    (z : Fin n → ℝ) :
    HasFDerivAt (endpointOccupationTest r ε δ)
      ((endpointOccupationPhi δ (z ⟨r, hr⟩) *
          deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z)) •
          endpointClusterSumLinear n r +
        (endpointOccupationProfile ε δ (endpointClusterSum r z) *
          deriv (endpointOccupationPhi δ) (z ⟨r, hr⟩)) •
          (ContinuousLinearMap.proj ⟨r, hr⟩ : (Fin n → ℝ) →L[ℝ] ℝ)) z := by
  have hS : HasFDerivAt (endpointClusterSum r) (endpointClusterSumLinear n r) z := by
    convert (endpointClusterSumLinear n r).hasFDerivAt (x := z) using 1
    exact funext (fun w => (endpointClusterSumLinear_apply n r w).symm)
  have hg := (((endpointOccupationProfile_contDiff ε δ).differentiable (by norm_num)
    (endpointClusterSum r z)).hasDerivAt).comp_hasFDerivAt z hS
  have hh := (((endpointOccupationPhi_contDiff δ).differentiable (by norm_num)
    (z ⟨r, hr⟩)).hasDerivAt).comp_hasFDerivAt z
    ((ContinuousLinearMap.proj ⟨r, hr⟩ : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt)
  have heq : endpointOccupationTest r ε δ = fun w : Fin n → ℝ =>
      endpointOccupationProfile ε δ (endpointClusterSum r w) * endpointOccupationPhi δ (w ⟨r, hr⟩) := by
    funext w
    simp only [endpointOccupationTest_eq_profile, dite_eq_left hr]
  rw [heq]
  simpa only [Function.comp_def, Pi.mul_def, Pi.mul_apply, ContinuousLinearMap.proj_apply,
    smul_smul, mul_comm, add_comm] using hg.mul hh

lemma endpointOccupationTest_vectorPartial_next (n r : ℕ) (hr : r < n) (ε δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) :
    vectorPartial (endpointOccupationTest r ε δ) i z =
      (endpointOccupationPhi δ (z ⟨r, hr⟩) *
        deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z)) *
          (if i.val < r then 1 else 0) +
      (endpointOccupationProfile ε δ (endpointClusterSum r z) *
        deriv (endpointOccupationPhi δ) (z ⟨r, hr⟩)) *
          (if i = ⟨r, hr⟩ then 1 else 0) := by
  unfold vectorPartial
  rw [(endpointOccupationTest_hasFDerivAt_next n r hr ε δ z).fderiv]
  simp only [add_apply, smul_apply,
    smul_eq_mul, endpointClusterSumLinear_single, ContinuousLinearMap.proj_apply, Pi.single_apply]
  congr 2
  by_cases hi : i = ⟨r, hr⟩ <;> simp [hi, eq_comm]

end LaguerreGeneral.Internal
