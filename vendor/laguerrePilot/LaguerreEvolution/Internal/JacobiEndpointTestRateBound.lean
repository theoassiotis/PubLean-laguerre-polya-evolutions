module

public import LaguerreEvolution.Internal.JacobiEndpointClusterBounds
public import LaguerreEvolution.Internal.EndpointOccupationTestBounds
public import LaguerreEvolution.Internal.EndpointSymmetricOccupationTest
public import LaguerreEvolution.Internal.EndpointSymmetricOccupationTestAlgebra
import Mathlib.Tactic

/-! Actual source-coefficient estimates for endpoint occupation test rates.
The scalar/finite estimates in this module are applied to the literal source
drift and diffusion, with their actual smooth-test derivatives. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma endpointClusterSum_eq_first_cluster (r k : ℕ) (z : Fin (r + k) → ℝ) :
    endpointClusterSum r z = jacobiFirstClusterSum r k z := by
  unfold endpointClusterSum
  rw [Finset.sum_filter, Fin.sum_univ_add]
  have hfirst (i : Fin r) : (Fin.castAdd k i).val < r := i.isLt
  have hext (j : Fin k) : ¬ (Fin.natAdd r j).val < r := by
    change ¬ r + j.val < r
    omega
  simp only [hfirst, hext, ite_true, ite_false, Finset.sum_const_zero, add_zero,
    jacobiFirstClusterSum]

lemma endpointOccupationPsi_weighted_slope (ε : ℝ) (hε : 0 < ε) (s : ℝ) (_hs : 0 ≤ s) :
    s * deriv (endpointOccupationPsi ε) s ≤ ε := by
  rw [endpointOccupationPsi_deriv ε hε.ne']
  have he := (Real.mul_exp_neg_le_exp_neg_one (s / ε)).trans
    (Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num))
  have hh := mul_le_mul_of_nonneg_left he hε.le
  have hid : ε * ((s / ε) * Real.exp (-(s / ε))) = s * Real.exp (-s / ε) := by
    rw [neg_div]
    field_simp
  rw [hid, mul_one] at hh
  exact hh

lemma endpoint_external_product_bounds (r k : ℕ) (δ : ℝ) (z : Fin (r + k) → ℝ) :
    0 ≤ (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) ∧
      (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ => (endpointOccupationPhi_bounds δ _).1
  · exact Finset.prod_le_one₀ (fun j _ => (endpointOccupationPhi_bounds δ _).1)
      (fun j _ => (endpointOccupationPhi_bounds δ _).2)

lemma endpoint_external_product_region (r k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin (r + k) → ℝ)
    (hn : (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) ≠ 0) :
    ∀ j : Fin k, δ < z (Fin.natAdd r j) := by
  intro j
  by_contra! hj
  apply hn
  exact Finset.prod_eq_zero (Finset.mem_univ j) (endpointOccupationPhi_zero δ hδ _ hj)

lemma endpoint_cluster_main_rate_lower (r k : ℕ) (a b θ ε δ : ℝ)
    (hθ : 0 ≤ θ) (hε : 0 < ε) (hδ : 0 < δ)
    (z : Fin (r + k) → ℝ) (hz : Function.Injective z)
    (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    (2 * θ * (r : ℝ) * (a + (r : ℝ) - 1)) *
        (deriv (endpointOccupationPsi ε) (jacobiFirstClusterSum r k z) *
          endpointOccupationChi δ (jacobiFirstClusterSum r k z) *
            ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) -
      (2 * θ * (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)) * ε ≤
    (deriv (endpointOccupationPsi ε) (jacobiFirstClusterSum r k z) *
      endpointOccupationChi δ (jacobiFirstClusterSum r k z) *
        ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) *
          ∑ i : Fin r, jacobiItoDrift (r + k) a b θ z (Fin.castAdd k i) := by
  let S := jacobiFirstClusterSum r k z
  let p := deriv (endpointOccupationPsi ε) S
  let χ := endpointOccupationChi δ S
  let Φ := ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))
  let C := 2 * θ * (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)
  have hSn : 0 ≤ S := (jacobiFirstClusterSum_cube_bounds r k z hzcube).1
  have hpn : 0 ≤ p := (endpointOccupationPsi_deriv_bounds ε hε S hSn).1
  have hχ := endpointOccupationChi_bounds δ S
  have hΦ := endpoint_external_product_bounds r k δ z
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hχΦ : 0 ≤ χ * Φ := mul_nonneg hχ.1 hΦ.1
  have hχΦ1 : χ * Φ ≤ 1 := (mul_le_mul_of_nonneg_right hχ.2 hΦ.1).trans (by simpa using hΦ.2)
  by_cases hn : χ * Φ = 0
  · have hh : p * χ * Φ = 0 := by
      calc
        _ = p * (χ * Φ) := by ring
        _ = 0 := by rw [hn, mul_zero]
    change _ * (p * χ * Φ) - C * ε ≤ (p * χ * Φ) * _
    rw [hh, mul_zero, zero_mul]
    simpa only [zero_sub] using neg_nonpos.mpr (mul_nonneg hC hε.le)
  · have hS : S ≤ δ / 2 := by
      by_contra! hh
      apply hn
      change endpointOccupationChi δ S * Φ = 0
      rw [endpointOccupationChi_zero δ hδ S hh.le, zero_mul]
    have hΦne : Φ ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hext := endpoint_external_product_region r k δ hδ z hΦne
    have hb := jacobi_first_cluster_source_inward_bound r k a b θ δ hθ hδ z hz hzcube hS
      (fun j => (hext j).le)
    have hmul := mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg hpn hχ.1) hΦ.1)
    have hsp := endpointOccupationPsi_weighted_slope ε hε S hSn
    have herr : S * (p * χ * Φ) ≤ ε := by
      calc
        _ = (S * p) * (χ * Φ) := by ring
        _ ≤ S * p := mul_le_of_le_one_right (mul_nonneg hSn hpn) hχΦ1
        _ ≤ ε := hsp
    have hCerr := mul_le_mul_of_nonneg_left herr hC
    change _ * (p * χ * Φ) - C * ε ≤ (p * χ * Φ) * _
    change _ - C * S ≤ _ at hb
    nlinarith only [hmul, hCerr]

lemma endpoint_cluster_curvature_rate_lower (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    -2 * |jacobiFirstClusterSum r k z * iteratedDeriv 2 (endpointOccupationPsi ε) (jacobiFirstClusterSum r k z)| *
        endpointOccupationChi δ (jacobiFirstClusterSum r k z) *
          (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) ≤
      (1 / 2 : ℝ) * iteratedDeriv 2 (endpointOccupationPsi ε) (jacobiFirstClusterSum r k z) *
        endpointOccupationChi δ (jacobiFirstClusterSum r k z) *
          (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) *
            (∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2) := by
  let S := jacobiFirstClusterSum r k z
  let d := iteratedDeriv 2 (endpointOccupationPsi ε) S
  let V := ∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2
  let χΦ := endpointOccupationChi δ S * ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))
  have hs : 0 ≤ S := (jacobiFirstClusterSum_cube_bounds r k z hzcube).1
  have hd : d ≤ 0 := by
    dsimp only [d]
    rw [endpointOccupationPsi_iteratedDeriv_two ε hε.ne']
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hv : V ≤ 4 * S := jacobi_first_cluster_variance_le r k z hzcube
  have hmul := mul_le_mul_of_nonpos_left hv hd
  have habs : |S * d| = -(S * d) := abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hd)
  have hbasic : -2 * |S * d| ≤ (1 / 2 : ℝ) * d * V := by rw [habs]; nlinarith only [hmul]
  have hχΦ : 0 ≤ χΦ := mul_nonneg (endpointOccupationChi_bounds δ S).1
    (endpoint_external_product_bounds r k δ z).1
  have hh := mul_le_mul_of_nonneg_right hbasic hχΦ
  change -2 * |S * d| * endpointOccupationChi δ S * _ ≤ (1 / 2 : ℝ) * d * endpointOccupationChi δ S * _ * V
  dsimp only [χΦ] at hh
  nlinarith only [hh]

lemma endpointOccupationProductTest_source_rate_identity (r k : ℕ) (a b θ ε δ : ℝ)
    (z : Fin (r + k) → ℝ) :
    (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * jacobiItoDrift (r + k) a b θ z i) +
      (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
        jacobiItoDiffusion (z i) ^ 2) =
      deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, jacobiItoDrift (r + k) a b θ z (Fin.castAdd k i)) +
      (1 / 2 : ℝ) * iteratedDeriv 2 (endpointOccupationProfile ε δ) (endpointClusterSum r z) *
        endpointOccupationExternal r k δ z *
          (∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2) +
      ∑ j : Fin k,
        ((deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j) +
        (1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2) := by
  have h1 : (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * jacobiItoDrift (r + k) a b θ z i) =
      deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, jacobiItoDrift (r + k) a b θ z (Fin.castAdd k i)) +
      ∑ j : Fin k,
        (deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j) := by
    rw [Fin.sum_univ_add]
    simp_rw [fun i => (endpointOccupationProductTest_cluster_jets r k ε δ z i).1,
      fun j => (endpointOccupationProductTest_external_jets r k ε δ z j).1]
    rw [← Finset.mul_sum]
  have h2 : (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z * jacobiItoDiffusion (z i) ^ 2) =
      iteratedDeriv 2 (endpointOccupationProfile ε δ) (endpointClusterSum r z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2) +
      ∑ j : Fin k,
        (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2 := by
    rw [Fin.sum_univ_add]
    simp_rw [fun i => (endpointOccupationProductTest_cluster_jets r k ε δ z i).2,
      fun j => (endpointOccupationProductTest_external_jets r k ε δ z j).2]
    rw [← Finset.mul_sum]
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  ring

lemma endpoint_cluster_drift_abs_le_total (r k : ℕ) (a b θ : ℝ) (z : Fin (r + k) → ℝ) :
    |∑ i : Fin r, jacobiItoDrift (r + k) a b θ z (Fin.castAdd k i)| ≤
      ∑ i : Fin (r + k), |jacobiItoDrift (r + k) a b θ z i| := by
  calc
    _ ≤ ∑ i : Fin r, |jacobiItoDrift (r + k) a b θ z (Fin.castAdd k i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)

lemma endpointOccupationExternalErase_bounds (r k : ℕ) (δ : ℝ) (j : Fin k) (z : Fin (r + k) → ℝ) :
    0 ≤ endpointOccupationExternalErase r k δ j z ∧ endpointOccupationExternalErase r k δ j z ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun l _ => (endpointOccupationPhi_bounds δ _).1
  · exact Finset.prod_le_one₀ (fun l _ => (endpointOccupationPhi_bounds δ _).1)
      (fun l _ => (endpointOccupationPhi_bounds δ _).2)

lemma endpoint_cluster_cutoff_drift_error_bound (r k : ℕ) (a b θ ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationChi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    |endpointOccupationPsi ε (jacobiFirstClusterSum r k z) * deriv (endpointOccupationChi δ) (jacobiFirstClusterSum r k z) *
      endpointOccupationExternal r k δ z * (∑ i : Fin r, jacobiItoDrift (r + k) a b θ z (Fin.castAdd k i))| ≤
      ε * (D : ℝ) * (∑ i : Fin (r + k), |jacobiItoDrift (r + k) a b θ z i|) := by
  have hψ := endpointOccupationPsi_bounds ε hε _ (jacobiFirstClusterSum_cube_bounds r k z hzcube).1
  have hΦ := endpointOccupationExternal_bounds r k δ z
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ.1, abs_of_nonneg hΦ.1]
  calc
    _ ≤ ε * (D : ℝ) * 1 * (∑ i : Fin (r + k), |jacobiItoDrift (r + k) a b θ z i|) := by
      gcongr
      · exact hΦ.1
      · exact hψ.2
      · exact hD _
      · exact hΦ.2
      · exact endpoint_cluster_drift_abs_le_total r k a b θ z
    _ = _ := by ring

lemma endpoint_cluster_cutoff_cross_error_bound (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationChi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    |deriv (endpointOccupationPsi ε) (jacobiFirstClusterSum r k z) *
      deriv (endpointOccupationChi δ) (jacobiFirstClusterSum r k z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2)| ≤ 4 * (D : ℝ) * ε := by
  let S := jacobiFirstClusterSum r k z
  let p := deriv (endpointOccupationPsi ε) S
  have hs := (jacobiFirstClusterSum_cube_bounds r k z hzcube).1
  have hp := (endpointOccupationPsi_deriv_bounds ε hε S hs).1
  have hV : 0 ≤ ∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hΦ := endpointOccupationExternal_bounds r k δ z
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hΦ.1, abs_of_nonneg hV]
  calc
    _ ≤ p * (D : ℝ) * 1 * (4 * S) := by
      gcongr
      · exact hΦ.1
      · exact hD _
      · exact hΦ.2
      · exact jacobi_first_cluster_variance_le r k z hzcube
    _ = 4 * (D : ℝ) * (S * p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (endpointOccupationPsi_weighted_slope ε hε S hs) (by positivity)

lemma endpoint_cluster_cutoff_curvature_error_bound (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |iteratedDeriv 2 (endpointOccupationChi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    |(1 / 2 : ℝ) * endpointOccupationPsi ε (jacobiFirstClusterSum r k z) *
      iteratedDeriv 2 (endpointOccupationChi δ) (jacobiFirstClusterSum r k z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2)| ≤ 2 * ε * (D : ℝ) * r := by
  have hs := jacobiFirstClusterSum_cube_bounds r k z hzcube
  have hψ := endpointOccupationPsi_bounds ε hε _ hs.1
  have hV : 0 ≤ ∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hVb : (∑ i : Fin r, jacobiItoDiffusion (z (Fin.castAdd k i)) ^ 2) ≤ 4 * (r : ℝ) :=
    (jacobi_first_cluster_variance_le r k z hzcube).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num))
  have hΦ := endpointOccupationExternal_bounds r k δ z
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ.1, abs_of_nonneg hΦ.1,
    abs_of_nonneg hV, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ε * (D : ℝ) * 1 * (4 * (r : ℝ)) := by
      gcongr
      · exact hΦ.1
      · exact hψ.2
      · exact hD _
      · exact hΦ.2
    _ = _ := by ring

lemma endpoint_external_drift_error_bound (r k : ℕ) (a b θ ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationPhi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    |∑ j : Fin k,
      (deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| ≤
      ε * (D : ℝ) * (∑ i : Fin (r + k), |jacobiItoDrift (r + k) a b θ z i|) := by
  have hs : 0 ≤ endpointClusterSum r z := endpointClusterSum_nonneg r z hzcube.1
  have hψ := endpointOccupationPsi_bounds ε hε _ hs
  have hχ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
  have hHn : 0 ≤ endpointOccupationProfile ε δ (endpointClusterSum r z) := mul_nonneg hψ.1 hχ.1
  have hHε : endpointOccupationProfile ε δ (endpointClusterSum r z) ≤ ε :=
    (mul_le_of_le_one_right hψ.1 hχ.2).trans hψ.2
  have hpoint (j : Fin k) :
      |(deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| ≤
        ε * (D : ℝ) * |jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| := by
    have hE := endpointOccupationExternalErase_bounds r k δ j z
    have hEn := hE.1
    have hE1 := hE.2
    have hDj := hD (z (Fin.natAdd r j))
    have hHE := mul_nonneg hHn hE.1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hHn, abs_of_nonneg hE.1]
    calc
      _ ≤ (D : ℝ) * (ε * 1) * |jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| := by
        gcongr
      _ = _ := by ring
  have hsum : (∑ j : Fin k, |jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)|) ≤
      ∑ i : Fin (r + k), |jacobiItoDrift (r + k) a b θ z i| := by
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _)
  calc
    _ ≤ ∑ j : Fin k, |(deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, ε * (D : ℝ) * |jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| :=
      Finset.sum_le_sum fun j _ => hpoint j
    _ = ε * (D : ℝ) * ∑ j : Fin k, |jacobiItoDrift (r + k) a b θ z (Fin.natAdd r j)| := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hε.le D.coe_nonneg)

lemma endpoint_external_curvature_error_bound (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |iteratedDeriv 2 (endpointOccupationPhi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    |∑ j : Fin k,
      (1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2| ≤ (1 / 2 : ℝ) * ε * (D : ℝ) * k := by
  have hs : 0 ≤ endpointClusterSum r z := endpointClusterSum_nonneg r z hzcube.1
  have hψ := endpointOccupationPsi_bounds ε hε _ hs
  have hχ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
  have hHn : 0 ≤ endpointOccupationProfile ε δ (endpointClusterSum r z) := mul_nonneg hψ.1 hχ.1
  have hHε : endpointOccupationProfile ε δ (endpointClusterSum r z) ≤ ε :=
    (mul_le_of_le_one_right hψ.1 hχ.2).trans hψ.2
  have hpoint (j : Fin k) :
      |(1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2| ≤ (1 / 2 : ℝ) * ε * (D : ℝ) := by
    have hE := endpointOccupationExternalErase_bounds r k δ j z
    have hEn := hE.1
    have hE1 := hE.2
    have hDj := hD (z (Fin.natAdd r j))
    have hHE := mul_nonneg hHn hE.1
    have hVn : 0 ≤ jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2 := sq_nonneg _
    have hVb : jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2 ≤ 1 := by
      rw [jacobiItoDiffusion_sq _ ⟨hzcube.1 _, hzcube.2 _⟩]
      nlinarith only [sq_nonneg (2 * z (Fin.natAdd r j) - 1)]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hHn, abs_of_nonneg hE.1,
      abs_of_nonneg hVn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * ((D : ℝ) * (ε * 1)) * 1 := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ j : Fin k, |(1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          jacobiItoDiffusion (z (Fin.natAdd r j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (1 / 2 : ℝ) * ε * (D : ℝ) := Finset.sum_le_sum fun j _ => hpoint j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma endpointOccupationProductTest_uniform_source_rate_lower (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ z : Fin (r + k) → ℝ,
      z ∈ Icc (0 : Fin (r + k) → ℝ) 1 → Function.Injective z →
      (2 * θ * (r : ℝ) * (a + (r : ℝ) - 1)) *
          (deriv (endpointOccupationPsi ε) (endpointClusterSum r z) *
            endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z) -
        2 * |endpointClusterSum r z * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r z)| *
          endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z -
        ε * (C : ℝ) * (1 + ∑ i, |jacobiItoDrift (r + k) a b θ z i|) ≤
      (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * jacobiItoDrift (r + k) a b θ z i) +
        (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
          jacobiItoDiffusion (z i) ^ 2) := by
  obtain ⟨Dχ, Dχχ, hDχ, hDχχ⟩ := endpointOccupationChi_derivative_bounds δ hδ
  obtain ⟨Dφ, Dφφ, hDφ, hDφφ⟩ := endpointOccupationPhi_derivative_bounds δ hδ
  have hdχ (s) : |deriv (endpointOccupationChi δ) s| ≤ (Dχ : ℝ) := by simpa only [Real.norm_eq_abs] using hDχ s
  have hdχχ (s) : |iteratedDeriv 2 (endpointOccupationChi δ) s| ≤ (Dχχ : ℝ) := by simpa only [Real.norm_eq_abs] using hDχχ s
  have hdφ (s) : |deriv (endpointOccupationPhi δ) s| ≤ (Dφ : ℝ) := by simpa only [Real.norm_eq_abs] using hDφ s
  have hdφφ (s) : |iteratedDeriv 2 (endpointOccupationPhi δ) s| ≤ (Dφφ : ℝ) := by simpa only [Real.norm_eq_abs] using hDφφ s
  let Ccl := 2 * θ * (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)
  let C₀ := Ccl + 4 * (Dχ : ℝ) + 2 * (Dχχ : ℝ) * r + (1 / 2 : ℝ) * (Dφφ : ℝ) * k
  let C₁ := (Dχ : ℝ) + (Dφ : ℝ)
  have hCcl : 0 ≤ Ccl := by dsimp only [Ccl]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨⟨C₀ + C₁, add_nonneg hC₀ hC₁⟩, ?_⟩
  intro ε hε z hzcube hz
  let D := ∑ i, |jacobiItoDrift (r + k) a b θ z i|
  have hDn : 0 ≤ D := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hmain := endpoint_cluster_main_rate_lower r k a b θ ε δ hθ hε hδ z hz hzcube
  have hcurv := endpoint_cluster_curvature_rate_lower r k ε δ hε z hzcube
  have herror₁ := (abs_le.mp (endpoint_cluster_cutoff_drift_error_bound r k a b θ ε δ hε Dχ hdχ z hzcube)).1
  have herror₂ := (abs_le.mp (endpoint_cluster_cutoff_cross_error_bound r k ε δ hε Dχ hdχ z hzcube)).1
  have herror₃ := (abs_le.mp (endpoint_cluster_cutoff_curvature_error_bound r k ε δ hε Dχχ hdχχ z hzcube)).1
  have hext₁ := (abs_le.mp (endpoint_external_drift_error_bound r k a b θ ε δ hε Dφ hdφ z hzcube)).1
  have hext₂ := (abs_le.mp (endpoint_external_curvature_error_bound r k ε δ hε Dφφ hdφφ z hzcube)).1
  have hsumlower :
      (2 * θ * (r : ℝ) * (a + (r : ℝ) - 1)) *
          (deriv (endpointOccupationPsi ε) (endpointClusterSum r z) *
            endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z) -
        2 * |endpointClusterSum r z * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r z)| *
          endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z -
        ε * C₀ - ε * C₁ * D ≤
      (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * jacobiItoDrift (r + k) a b θ z i) +
        (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
          jacobiItoDiffusion (z i) ^ 2) := by
    rw [endpointOccupationProductTest_source_rate_identity, endpointOccupationProfile_deriv ε hε.ne',
      endpointOccupationProfile_iteratedDeriv_two ε hε.ne', Finset.sum_add_distrib]
    simp only [endpointClusterSum_eq_first_cluster]
    dsimp only [C₀, C₁, Ccl, D]
    dsimp only [endpointOccupationExternal] at herror₁ herror₂ herror₃
    simp only [endpointClusterSum_eq_first_cluster] at hext₁ hext₂
    simp only [endpointOccupationExternal, endpointOccupationPsi_deriv ε hε.ne',
      endpointOccupationPsi_iteratedDeriv_two ε hε.ne'] at hmain hcurv herror₂ ⊢
    nlinarith only [hmain, hcurv, herror₁, herror₂, herror₃, hext₁, hext₂]
  have hcoarse : ε * C₀ + ε * C₁ * D ≤ ε * (C₀ + C₁) * (1 + D) := by
    nlinarith only [mul_nonneg (mul_nonneg hε.le hC₀) hDn, mul_nonneg hε.le hC₁]
  change _ - ε * (C₀ + C₁) * (1 + D) ≤ _
  linarith only [hsumlower, hcoarse]

lemma jacobiItoDrift_sum_abs_permutation (n : ℕ) (a b θ : ℝ) (z : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i, |jacobiItoDrift n a b θ (z ∘ σ) i|) = ∑ i, |jacobiItoDrift n a b θ z i| := by
  change (∑ i, |jacobiItoDrift n a b θ (fun j => z (σ j)) i|) = _
  simp_rw [jacobiItoDrift_permutation]
  exact Fintype.sum_equiv σ (fun i => |jacobiItoDrift n a b θ z (σ i)|)
    (fun i => |jacobiItoDrift n a b θ z i|) (fun _ => rfl)

lemma endpointSymmetricOccupationTest_uniform_generator_lower (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ z : Fin (r + k) → ℝ,
      z ∈ Icc (0 : Fin (r + k) → ℝ) 1 → Function.Injective z →
      (2 * θ * (r : ℝ) * (a + (r : ℝ) - 1)) *
        (∑ σ : Equiv.Perm (Fin (r + k)),
          deriv (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ)) *
            endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ)) -
        2 * (∑ σ : Equiv.Perm (Fin (r + k)),
          |endpointClusterSum r (z ∘ σ) * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
            endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ)) -
        ε * (C : ℝ) * (1 + ∑ i, |jacobiItoDrift (r + k) a b θ z i|) ≤
      symmetricJacobiGeneratorExtension (r + k) a b θ (endpointSymmetricOccupationTest r k ε δ) z := by
  obtain ⟨C, hC⟩ := endpointOccupationProductTest_uniform_source_rate_lower r k a b θ δ hθ hδ
  let N := Fintype.card (Equiv.Perm (Fin (r + k)))
  refine ⟨(N : ℝ≥0) * C, ?_⟩
  intro ε hε z hzcube hz
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (r + k)))))
    (fun σ _ => hC ε hε (z ∘ σ) ⟨fun i => hzcube.1 (σ i), fun i => hzcube.2 (σ i)⟩
      (hz.comp σ.injective))
  simp_rw [jacobiItoDrift_sum_abs_permutation] at hh
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hh
  rw [endpointSymmetricOccupationTest_extension_eq_sum_Ito_rates r k a b θ ε δ z hz hzcube]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, N]
  simp only [mul_assoc, ← Finset.mul_sum] at hh ⊢
  convert hh using 1
  ring

end LaguerreGeneral.Internal
