module

public import LaguerreEvolution.Internal.LaguerreEndpointClusterBounds
public import LaguerreEvolution.Internal.JacobiEndpointTestRateBound
import Mathlib.Tactic

/-! Actual Laguerre endpoint occupation test rates, globally on the nonnegative
orthant. Flat cutoff jets control the unbounded square-root diffusion. -/

@[expose] public section
open Set Filter
open scoped NNReal BigOperators Topology
namespace LaguerreGeneral.Internal

lemma endpointClusterSum_eq_laguerre_first_cluster (r k : ℕ) (z : Fin (r+k) → ℝ) :
    endpointClusterSum r z = laguerreFirstClusterSum r k z :=
  endpointClusterSum_eq_first_cluster r k z

lemma laguerre_endpoint_cluster_main_rate_lower (r k : ℕ) (d θ ε δ : ℝ)
    (hθ : 0 ≤ θ) (hε : 0 < ε) (hδ : 0 < δ)
    (z : Fin (r + k) → ℝ) (hz : Function.Injective z)
    (hzn : ∀ i, 0 ≤ z i) :
    (laguerreTraceDimension r d θ) *
        (deriv (endpointOccupationPsi ε) (laguerreFirstClusterSum r k z) *
          endpointOccupationChi δ (laguerreFirstClusterSum r k z) *
            ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) -
      (8 * θ * (k : ℝ) / δ) * ε ≤
    (deriv (endpointOccupationPsi ε) (laguerreFirstClusterSum r k z) *
      endpointOccupationChi δ (laguerreFirstClusterSum r k z) *
        ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) *
          ∑ i : Fin r, laguerreItoDrift (r + k) d θ z (Fin.castAdd k i) := by
  let S := laguerreFirstClusterSum r k z
  let p := deriv (endpointOccupationPsi ε) S
  let χ := endpointOccupationChi δ S
  let Φ := ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))
  let C := 8 * θ * (k : ℝ) / δ
  have hSn : 0 ≤ S := (laguerreFirstClusterSum_nonneg r k z hzn)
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
    have hb := laguerre_first_cluster_source_inward_bound r k d θ δ hθ hδ z hz hzn hS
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

lemma laguerre_endpoint_cluster_curvature_rate_lower (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (z : Fin (r + k) → ℝ) (hzn : ∀ i, 0 ≤ z i) :
    -2 * |laguerreFirstClusterSum r k z * iteratedDeriv 2 (endpointOccupationPsi ε) (laguerreFirstClusterSum r k z)| *
        endpointOccupationChi δ (laguerreFirstClusterSum r k z) *
          (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) ≤
      (1 / 2 : ℝ) * iteratedDeriv 2 (endpointOccupationPsi ε) (laguerreFirstClusterSum r k z) *
        endpointOccupationChi δ (laguerreFirstClusterSum r k z) *
          (∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))) *
            (∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2) := by
  let S := laguerreFirstClusterSum r k z
  let d := iteratedDeriv 2 (endpointOccupationPsi ε) S
  let V := ∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2
  let χΦ := endpointOccupationChi δ S * ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))
  have hs : 0 ≤ S := (laguerreFirstClusterSum_nonneg r k z hzn)
  have hd : d ≤ 0 := by
    dsimp only [d]
    rw [endpointOccupationPsi_iteratedDeriv_two ε hε.ne']
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hv : V ≤ 4 * S := (laguerre_first_cluster_variance r k z hzn).le
  have hmul := mul_le_mul_of_nonpos_left hv hd
  have habs : |S * d| = -(S * d) := abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hd)
  have hbasic : -2 * |S * d| ≤ (1 / 2 : ℝ) * d * V := by rw [habs]; nlinarith only [hmul]
  have hχΦ : 0 ≤ χΦ := mul_nonneg (endpointOccupationChi_bounds δ S).1
    (endpoint_external_product_bounds r k δ z).1
  have hh := mul_le_mul_of_nonneg_right hbasic hχΦ
  change -2 * |S * d| * endpointOccupationChi δ S * _ ≤ (1 / 2 : ℝ) * d * endpointOccupationChi δ S * _ * V
  dsimp only [χΦ] at hh
  nlinarith only [hh]

lemma laguerre_endpointOccupationProductTest_source_rate_identity (r k : ℕ) (d θ ε δ : ℝ)
    (z : Fin (r + k) → ℝ) :
    (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * laguerreItoDrift (r + k) d θ z i) +
      (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
        laguerreItoDiffusion (z i) ^ 2) =
      deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, laguerreItoDrift (r + k) d θ z (Fin.castAdd k i)) +
      (1 / 2 : ℝ) * iteratedDeriv 2 (endpointOccupationProfile ε δ) (endpointClusterSum r z) *
        endpointOccupationExternal r k δ z *
          (∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2) +
      ∑ j : Fin k,
        ((deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            laguerreItoDrift (r + k) d θ z (Fin.natAdd r j) +
        (1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2) := by
  have h1 : (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * laguerreItoDrift (r + k) d θ z i) =
      deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, laguerreItoDrift (r + k) d θ z (Fin.castAdd k i)) +
      ∑ j : Fin k,
        (deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            laguerreItoDrift (r + k) d θ z (Fin.natAdd r j) := by
    rw [Fin.sum_univ_add]
    simp_rw [fun i => (endpointOccupationProductTest_cluster_jets r k ε δ z i).1,
      fun j => (endpointOccupationProductTest_external_jets r k ε δ z j).1]
    rw [← Finset.mul_sum]
  have h2 : (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z * laguerreItoDiffusion (z i) ^ 2) =
      iteratedDeriv 2 (endpointOccupationProfile ε δ) (endpointClusterSum r z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2) +
      ∑ j : Fin k,
        (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
          (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
            laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2 := by
    rw [Fin.sum_univ_add]
    simp_rw [fun i => (endpointOccupationProductTest_cluster_jets r k ε δ z i).2,
      fun j => (endpointOccupationProductTest_external_jets r k ε δ z j).2]
    rw [← Finset.mul_sum]
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  ring

lemma laguerre_endpoint_cluster_drift_abs_le_total (r k : ℕ) (d θ : ℝ) (z : Fin (r + k) → ℝ) :
    |∑ i : Fin r, laguerreItoDrift (r + k) d θ z (Fin.castAdd k i)| ≤
      ∑ i : Fin (r + k), |laguerreItoDrift (r + k) d θ z i| := by
  calc
    _ ≤ ∑ i : Fin r, |laguerreItoDrift (r + k) d θ z (Fin.castAdd k i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)

lemma laguerre_endpoint_cluster_cutoff_drift_error_bound (r k : ℕ) (d θ ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationChi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzn : ∀ i, 0 ≤ z i) :
    |endpointOccupationPsi ε (laguerreFirstClusterSum r k z) * deriv (endpointOccupationChi δ) (laguerreFirstClusterSum r k z) *
      endpointOccupationExternal r k δ z * (∑ i : Fin r, laguerreItoDrift (r + k) d θ z (Fin.castAdd k i))| ≤
      ε * (D : ℝ) * (∑ i : Fin (r + k), |laguerreItoDrift (r + k) d θ z i|) := by
  have hψ := endpointOccupationPsi_bounds ε hε _ (laguerreFirstClusterSum_nonneg r k z hzn)
  have hΦ := endpointOccupationExternal_bounds r k δ z
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ.1, abs_of_nonneg hΦ.1]
  calc
    _ ≤ ε * (D : ℝ) * 1 * (∑ i : Fin (r + k), |laguerreItoDrift (r + k) d θ z i|) := by
      gcongr
      · exact hΦ.1
      · exact hψ.2
      · exact hD _
      · exact hΦ.2
      · exact laguerre_endpoint_cluster_drift_abs_le_total r k d θ z
    _ = _ := by ring

lemma laguerre_endpoint_cluster_cutoff_cross_error_bound (r k : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationChi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzn : ∀ i, 0 ≤ z i) :
    |deriv (endpointOccupationPsi ε) (laguerreFirstClusterSum r k z) *
      deriv (endpointOccupationChi δ) (laguerreFirstClusterSum r k z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2)| ≤ 4 * (D : ℝ) * ε := by
  let S := laguerreFirstClusterSum r k z
  let p := deriv (endpointOccupationPsi ε) S
  have hs := (laguerreFirstClusterSum_nonneg r k z hzn)
  have hp := (endpointOccupationPsi_deriv_bounds ε hε S hs).1
  have hV : 0 ≤ ∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hΦ := endpointOccupationExternal_bounds r k δ z
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hΦ.1, abs_of_nonneg hV]
  calc
    _ ≤ p * (D : ℝ) * 1 * (4 * S) := by
      gcongr
      · exact hΦ.1
      · exact hD _
      · exact hΦ.2
      · exact (laguerre_first_cluster_variance r k z hzn).le
    _ = 4 * (D : ℝ) * (S * p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (endpointOccupationPsi_weighted_slope ε hε S hs) (by positivity)

lemma laguerre_endpoint_cluster_cutoff_curvature_error_bound (r k : ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ)
    (D : ℝ≥0) (hD : ∀ s, |iteratedDeriv 2 (endpointOccupationChi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzn : ∀ i, 0 ≤ z i) :
    |(1 / 2 : ℝ) * endpointOccupationPsi ε (laguerreFirstClusterSum r k z) *
      iteratedDeriv 2 (endpointOccupationChi δ) (laguerreFirstClusterSum r k z) * endpointOccupationExternal r k δ z *
        (∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2)| ≤ 2 * ε * (D : ℝ) * δ := by
  have hs := laguerreFirstClusterSum_nonneg r k z hzn
  have hψ := endpointOccupationPsi_bounds ε hε _ hs
  by_cases hS : laguerreFirstClusterSum r k z ≤ δ/2
  · have hV : 0 ≤ ∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hVb : (∑ i : Fin r, laguerreItoDiffusion (z (Fin.castAdd k i)) ^ 2) ≤ 4 * δ := by
      rw [laguerre_first_cluster_variance r k z hzn]
      have hh : laguerreFirstClusterSum r k z ≤ δ := by linarith
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    have hΦ := endpointOccupationExternal_bounds r k δ z
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ.1, abs_of_nonneg hΦ.1,
      abs_of_nonneg hV, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * ε * (D : ℝ) * 1 * (4 * δ) := by
        gcongr
        · exact hΦ.1
        · exact hψ.2
        · exact hD _
        · exact hΦ.2
      _ = _ := by ring
  · have hz := (endpointOccupationChi_flat_outside δ hδ _ (by
      intro hh; exact hS hh.2)).2
    rw [hz,mul_zero,zero_mul,zero_mul,abs_zero]
    positivity

lemma laguerre_endpoint_external_drift_error_bound (r k : ℕ) (d θ ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationPhi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzn : ∀ i, 0 ≤ z i) :
    |∑ j : Fin k,
      (deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| ≤
      ε * (D : ℝ) * (∑ i : Fin (r + k), |laguerreItoDrift (r + k) d θ z i|) := by
  have hs : 0 ≤ endpointClusterSum r z := endpointClusterSum_nonneg r z hzn
  have hψ := endpointOccupationPsi_bounds ε hε _ hs
  have hχ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
  have hHn : 0 ≤ endpointOccupationProfile ε δ (endpointClusterSum r z) := mul_nonneg hψ.1 hχ.1
  have hHε : endpointOccupationProfile ε δ (endpointClusterSum r z) ≤ ε :=
    (mul_le_of_le_one_right hψ.1 hχ.2).trans hψ.2
  have hpoint (j : Fin k) :
      |(deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| ≤
        ε * (D : ℝ) * |laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| := by
    have hE := endpointOccupationExternalErase_bounds r k δ j z
    have hEn := hE.1
    have hE1 := hE.2
    have hDj := hD (z (Fin.natAdd r j))
    have hHE := mul_nonneg hHn hE.1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hHn, abs_of_nonneg hE.1]
    calc
      _ ≤ (D : ℝ) * (ε * 1) * |laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| := by
        gcongr
      _ = _ := by ring
  have hsum : (∑ j : Fin k, |laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)|) ≤
      ∑ i : Fin (r + k), |laguerreItoDrift (r + k) d θ z i| := by
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _)
  calc
    _ ≤ ∑ j : Fin k, |(deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, ε * (D : ℝ) * |laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| :=
      Finset.sum_le_sum fun j _ => hpoint j
    _ = ε * (D : ℝ) * ∑ j : Fin k, |laguerreItoDrift (r + k) d θ z (Fin.natAdd r j)| := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hε.le D.coe_nonneg)

lemma laguerre_endpoint_external_curvature_error_bound (r k : ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ)
    (D : ℝ≥0) (hD : ∀ s, |iteratedDeriv 2 (endpointOccupationPhi δ) s| ≤ D)
    (z : Fin (r + k) → ℝ) (hzn : ∀ i, 0 ≤ z i) :
    |∑ j : Fin k,
      (1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2| ≤ 4 * ε * (D : ℝ) * δ * k := by
  have hs : 0 ≤ endpointClusterSum r z := endpointClusterSum_nonneg r z hzn
  have hψ := endpointOccupationPsi_bounds ε hε _ hs
  have hχ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
  have hHn : 0 ≤ endpointOccupationProfile ε δ (endpointClusterSum r z) := mul_nonneg hψ.1 hχ.1
  have hHε : endpointOccupationProfile ε δ (endpointClusterSum r z) ≤ ε :=
    (mul_le_of_le_one_right hψ.1 hχ.2).trans hψ.2
  have hpoint (j : Fin k) :
      |(1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2| ≤ 4 * ε * (D : ℝ) * δ := by
    by_cases hj : z (Fin.natAdd r j) ∈ Icc δ (2*δ)
    · have hE := endpointOccupationExternalErase_bounds r k δ j z
      have hEn := hE.1
      have hE1 := hE.2
      have hDj := hD (z (Fin.natAdd r j))
      have hHE := mul_nonneg hHn hE.1
      have hVn : 0 ≤ laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2 := sq_nonneg _
      have hVb : laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2 ≤ 8*δ := by
        rw [laguerreItoDiffusion_sq _ (hzn _)]
        linarith only [hj.2]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hHn, abs_of_nonneg hE.1,
        abs_of_nonneg hVn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        _ ≤ (1 / 2 : ℝ) * ((D : ℝ) * (ε * 1)) * (8*δ) := by gcongr
        _ = _ := by ring
    · rw [(endpointOccupationPhi_flat_outside δ hδ _ hj).2]
      simp only [mul_zero,zero_mul,abs_zero]
      positivity
  calc
    _ ≤ ∑ j : Fin k, |(1 / 2 : ℝ) * (iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)) *
          laguerreItoDiffusion (z (Fin.natAdd r j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, 4 * ε * (D : ℝ) * δ := Finset.sum_le_sum fun j _ => hpoint j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

lemma laguerre_endpointOccupationProductTest_uniform_source_rate_lower (r k : ℕ) (d θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ z : Fin (r + k) → ℝ,
      (∀ i, 0 ≤ z i) → Function.Injective z →
      (laguerreTraceDimension r d θ) *
          (deriv (endpointOccupationPsi ε) (endpointClusterSum r z) *
            endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z) -
        2 * |endpointClusterSum r z * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r z)| *
          endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z -
        ε * (C : ℝ) * (1 + ∑ i, |laguerreItoDrift (r + k) d θ z i|) ≤
      (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * laguerreItoDrift (r + k) d θ z i) +
        (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
          laguerreItoDiffusion (z i) ^ 2) := by
  obtain ⟨Dχ, Dχχ, hDχ, hDχχ⟩ := endpointOccupationChi_derivative_bounds δ hδ
  obtain ⟨Dφ, Dφφ, hDφ, hDφφ⟩ := endpointOccupationPhi_derivative_bounds δ hδ
  have hdχ (s) : |deriv (endpointOccupationChi δ) s| ≤ (Dχ : ℝ) := by simpa only [Real.norm_eq_abs] using hDχ s
  have hdχχ (s) : |iteratedDeriv 2 (endpointOccupationChi δ) s| ≤ (Dχχ : ℝ) := by simpa only [Real.norm_eq_abs] using hDχχ s
  have hdφ (s) : |deriv (endpointOccupationPhi δ) s| ≤ (Dφ : ℝ) := by simpa only [Real.norm_eq_abs] using hDφ s
  have hdφφ (s) : |iteratedDeriv 2 (endpointOccupationPhi δ) s| ≤ (Dφφ : ℝ) := by simpa only [Real.norm_eq_abs] using hDφφ s
  let Ccl := 8 * θ * (k : ℝ) / δ
  let C₀ := Ccl + 4 * (Dχ : ℝ) + 2 * (Dχχ : ℝ) * δ + 4 * (Dφφ : ℝ) * δ * k
  let C₁ := (Dχ : ℝ) + (Dφ : ℝ)
  have hCcl : 0 ≤ Ccl := by dsimp only [Ccl]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨⟨C₀ + C₁, add_nonneg hC₀ hC₁⟩, ?_⟩
  intro ε hε z hzn hz
  let D := ∑ i, |laguerreItoDrift (r + k) d θ z i|
  have hDn : 0 ≤ D := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hmain := laguerre_endpoint_cluster_main_rate_lower r k d θ ε δ hθ hε hδ z hz hzn
  have hcurv := laguerre_endpoint_cluster_curvature_rate_lower r k ε δ hε z hzn
  have herror₁ := (abs_le.mp (laguerre_endpoint_cluster_cutoff_drift_error_bound r k d θ ε δ hε Dχ hdχ z hzn)).1
  have herror₂ := (abs_le.mp (laguerre_endpoint_cluster_cutoff_cross_error_bound r k ε δ hε Dχ hdχ z hzn)).1
  have herror₃ := (abs_le.mp (laguerre_endpoint_cluster_cutoff_curvature_error_bound r k ε δ hε hδ Dχχ hdχχ z hzn)).1
  have hext₁ := (abs_le.mp (laguerre_endpoint_external_drift_error_bound r k d θ ε δ hε Dφ hdφ z hzn)).1
  have hext₂ := (abs_le.mp (laguerre_endpoint_external_curvature_error_bound r k ε δ hε hδ Dφφ hdφφ z hzn)).1
  have hsumlower :
      (laguerreTraceDimension r d θ) *
          (deriv (endpointOccupationPsi ε) (endpointClusterSum r z) *
            endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z) -
        2 * |endpointClusterSum r z * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r z)| *
          endpointOccupationChi δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z -
        ε * C₀ - ε * C₁ * D ≤
      (∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i z * laguerreItoDrift (r + k) d θ z i) +
        (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i z *
          laguerreItoDiffusion (z i) ^ 2) := by
    rw [laguerre_endpointOccupationProductTest_source_rate_identity, endpointOccupationProfile_deriv ε hε.ne',
      endpointOccupationProfile_iteratedDeriv_two ε hε.ne', Finset.sum_add_distrib]
    simp only [endpointClusterSum_eq_laguerre_first_cluster]
    dsimp only [C₀, C₁, Ccl, D]
    dsimp only [endpointOccupationExternal] at herror₁ herror₂ herror₃
    simp only [endpointClusterSum_eq_laguerre_first_cluster] at hext₁ hext₂
    simp only [endpointOccupationExternal, endpointOccupationPsi_deriv ε hε.ne',
      endpointOccupationPsi_iteratedDeriv_two ε hε.ne'] at hmain hcurv herror₂ ⊢
    nlinarith only [hmain, hcurv, herror₁, herror₂, herror₃, hext₁, hext₂]
  have hcoarse : ε * C₀ + ε * C₁ * D ≤ ε * (C₀ + C₁) * (1 + D) := by
    nlinarith only [mul_nonneg (mul_nonneg hε.le hC₀) hDn, mul_nonneg hε.le hC₁]
  change _ - ε * (C₀ + C₁) * (1 + D) ≤ _
  linarith only [hsumlower, hcoarse]


lemma endpointOccupationProfile_deriv_bound_nonneg (ε δ : ℝ) (hε : 0 < ε)
    (D : ℝ≥0) (hD : ∀ s, |deriv (endpointOccupationChi δ) s| ≤ D)
    (s : ℝ) (hs : 0 ≤ s) :
    |deriv (endpointOccupationProfile ε δ) s| ≤ 1+ε*(D : ℝ) := by
  have hp := endpointOccupationPsi_deriv_bounds ε hε s hs
  have hψ := endpointOccupationPsi_bounds ε hε s hs
  have hχ := endpointOccupationChi_bounds δ s
  rw [endpointOccupationProfile_deriv ε hε.ne',← endpointOccupationPsi_deriv ε hε.ne']
  calc
    _ ≤ |deriv (endpointOccupationPsi ε) s * endpointOccupationChi δ s| +
      |endpointOccupationPsi ε s * deriv (endpointOccupationChi δ) s| := abs_add_le _ _
    _ = deriv (endpointOccupationPsi ε) s * endpointOccupationChi δ s +
      endpointOccupationPsi ε s * |deriv (endpointOccupationChi δ) s| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg hχ.1,abs_of_nonneg hψ.1]
    _ ≤ 1*1+ε*(D : ℝ) := by
      gcongr
      · exact hχ.1
      · exact hp.2
      · exact hχ.2
      · exact hψ.2
      · exact hD _
    _ = _ := by ring

lemma laguerre_endpointOccupationProductTest_noise_gradient_bound (r k : ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ z : Fin (r+k) → ℝ, (∀ i, 0 ≤ z i) → ∀ i,
      |vectorPartial (endpointOccupationProductTest r k ε δ) i z *
        laguerreItoDiffusion (z i)| ≤ C := by
  obtain ⟨Dχ,Dχχ,hDχ,hDχχ⟩ := endpointOccupationChi_derivative_bounds δ hδ
  obtain ⟨Dφ,Dφφ,hDφ,hDφφ⟩ := endpointOccupationPhi_derivative_bounds δ hδ
  have hdχ (s) : |deriv (endpointOccupationChi δ) s| ≤ (Dχ : ℝ) := by
    simpa only [Real.norm_eq_abs] using hDχ s
  have hdφ (s) : |deriv (endpointOccupationPhi δ) s| ≤ (Dφ : ℝ) := by
    simpa only [Real.norm_eq_abs] using hDφ s
  let A := (1+ε*(Dχ : ℝ))*(2*Real.sqrt δ)
  let B := ε*(Dφ : ℝ)*(2*Real.sqrt (2*δ))
  have hAn : 0 ≤ A := by dsimp only [A]; positivity
  have hBn : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨⟨A+B,add_nonneg hAn hBn⟩,?_⟩
  intro z hzn i
  have hS : 0 ≤ endpointClusterSum r z := endpointClusterSum_nonneg r z hzn
  have hcluster (j : Fin r) :
      |vectorPartial (endpointOccupationProductTest r k ε δ) (Fin.castAdd k j) z *
        laguerreItoDiffusion (z (Fin.castAdd k j))| ≤ A+B := by
    rw [(endpointOccupationProductTest_cluster_jets r k ε δ z j).1]
    by_cases hcap : endpointClusterSum r z ≤ δ/2
    · have hzcap : z (Fin.castAdd k j) ≤ δ := by
        have hj := laguerre_first_cluster_coordinate_le_sum r k z hzn j
        rw [← endpointClusterSum_eq_laguerre_first_cluster] at hj
        linarith only [hj,hcap,hδ]
      have hsig := laguerreItoDiffusion_bound δ _ (hzn _) hzcap
      have hgrad := endpointOccupationProfile_deriv_bound_nonneg ε δ hε Dχ hdχ _ hS
      have hE := endpointOccupationExternal_bounds r k δ z
      have hEn := hE.1
      have hE1 := hE.2
      rw [abs_mul,abs_mul,abs_of_nonneg hE.1]
      have hsiga : |laguerreItoDiffusion (z (Fin.castAdd k j))| ≤ 2*Real.sqrt δ := by
        simpa only [Real.norm_eq_abs] using hsig
      calc
        _ ≤ (1+ε*(Dχ : ℝ))*1*(2*Real.sqrt δ) := by gcongr
        _ = A := by dsimp only [A]; ring
        _ ≤ A+B := le_add_of_nonneg_right hBn
    · have hχ : endpointOccupationChi δ (endpointClusterSum r z)=0 :=
        endpointOccupationChi_zero δ hδ _ (le_of_not_ge hcap)
      have hχ' := (endpointOccupationChi_flat_outside δ hδ _ (by
        intro hh; exact hcap hh.2)).1
      rw [endpointOccupationProfile_deriv ε hε.ne',hχ,hχ',mul_zero,mul_zero,add_zero,
        zero_mul,zero_mul,abs_zero]
      exact add_nonneg hAn hBn
  have hext (j : Fin k) :
      |vectorPartial (endpointOccupationProductTest r k ε δ) (Fin.natAdd r j) z *
        laguerreItoDiffusion (z (Fin.natAdd r j))| ≤ A+B := by
    rw [(endpointOccupationProductTest_external_jets r k ε δ z j).1]
    by_cases hcap : z (Fin.natAdd r j) ∈ Icc δ (2*δ)
    · have hψ := endpointOccupationPsi_bounds ε hε _ hS
      have hχ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
      have hHn : 0 ≤ endpointOccupationProfile ε δ (endpointClusterSum r z) :=
        mul_nonneg hψ.1 hχ.1
      have hHε : endpointOccupationProfile ε δ (endpointClusterSum r z) ≤ ε :=
        (mul_le_of_le_one_right hψ.1 hχ.2).trans hψ.2
      have hE := endpointOccupationExternalErase_bounds r k δ j z
      have hEn := hE.1
      have hE1 := hE.2
      have hDj := hdφ (z (Fin.natAdd r j))
      have hHE := mul_nonneg hHn hE.1
      have hsig : |laguerreItoDiffusion (z (Fin.natAdd r j))| ≤ 2*Real.sqrt (2*δ) := by
        simpa only [Real.norm_eq_abs] using laguerreItoDiffusion_bound (2*δ) _ (hzn _) hcap.2
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hHn,abs_of_nonneg hE.1]
      calc
        _ ≤ (Dφ : ℝ)*(ε*1)*(2*Real.sqrt (2*δ)) := by gcongr
        _ = B := by dsimp only [B]; ring
        _ ≤ A+B := le_add_of_nonneg_left hAn
    · rw [(endpointOccupationPhi_flat_outside δ hδ _ hcap).1]
      simp only [zero_mul,abs_zero]
      exact add_nonneg hAn hBn
  exact Fin.addCases hcluster hext i

lemma laguerre_endpointSymmetricOccupationTest_noise_gradient_bound (r k : ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ z : Fin (r+k) → ℝ, (∀ i, 0 ≤ z i) → ∀ i,
      |vectorPartial (endpointSymmetricOccupationTest r k ε δ) i z *
        laguerreItoDiffusion (z i)| ≤ C := by
  obtain ⟨C,hC⟩ := laguerre_endpointOccupationProductTest_noise_gradient_bound r k ε δ hε hδ
  let N := Fintype.card (Equiv.Perm (Fin (r+k)))
  refine ⟨(N : ℝ≥0)*C,?_⟩
  intro z hzn i
  unfold endpointSymmetricOccupationTest
  rw [endpoint_vectorPartial_sum (r+k) _ (fun σ =>
    (endpoint_C2_comp_perm_contDiff (r+k) _ (endpointOccupationProductTest_contDiff r k ε δ) σ).differentiable
      (by norm_num))]
  simp only [endpoint_vectorPartial_comp_perm (r+k) _
    (endpointOccupationProductTest_contDiff r k ε δ),Finset.sum_mul]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin (r+k)),
      |vectorPartial (endpointOccupationProductTest r k ε δ) (σ.symm i) (z ∘ σ) *
        laguerreItoDiffusion (z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin (r+k)), (C : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
        hC (z ∘ σ) (fun j => hzn (σ j)) (σ.symm i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        NNReal.coe_mul,NNReal.coe_natCast,N]

lemma laguerreItoDrift_sum_abs_permutation (n : ℕ) (d θ : ℝ) (z : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i, |laguerreItoDrift n d θ (z ∘ σ) i|) = ∑ i, |laguerreItoDrift n d θ z i| := by
  change (∑ i, |laguerreItoDrift n d θ (fun j => z (σ j)) i|) = _
  simp_rw [laguerreItoDrift_permutation]
  exact Fintype.sum_equiv σ (fun i => |laguerreItoDrift n d θ z (σ i)|)
    (fun i => |laguerreItoDrift n d θ z i|) (fun _ => rfl)

lemma laguerre_endpoint_C2_Ito_rate_comp_perm (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (σ : Equiv.Perm (Fin n))
    (z : Fin n → ℝ) :
    ((∑ i, vectorPartial (fun w => f (w ∘ σ)) i z * laguerreItoDrift n d θ z i) +
      (1/2 : ℝ)*∑ i, vectorSecondPartial (fun w => f (w ∘ σ)) i i z *
        laguerreItoDiffusion (z i)^2) =
    ((∑ i, vectorPartial f i (z ∘ σ) * laguerreItoDrift n d θ (z ∘ σ) i) +
      (1/2 : ℝ)*∑ i, vectorSecondPartial f i i (z ∘ σ) *
        laguerreItoDiffusion ((z ∘ σ) i)^2) := by
  simp only [endpoint_vectorPartial_comp_perm n f hf,endpoint_vectorSecondPartial_comp_perm n f hf]
  congr 1
  · refine Fintype.sum_equiv σ.symm _ _ (fun i => ?_)
    have hb : laguerreItoDrift n d θ (z ∘ σ) (σ.symm i) = laguerreItoDrift n d θ z i := by
      simpa only [Function.comp_def,Equiv.apply_symm_apply] using
        laguerreItoDrift_permutation n d θ z σ (σ.symm i)
    rw [hb]
  · congr 1
    exact Fintype.sum_equiv σ.symm _ _ (fun i => by
      simp only [Function.comp_apply,Equiv.apply_symm_apply])

lemma laguerre_endpoint_C2_Ito_rate_sum {α : Type*} [Fintype α] (n : ℕ) (d θ : ℝ)
    (f : α → (Fin n → ℝ) → ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a)) (z : Fin n → ℝ) :
    ((∑ i, vectorPartial (fun w => ∑ c, f c w) i z * laguerreItoDrift n d θ z i) +
      (1/2 : ℝ)*∑ i, vectorSecondPartial (fun w => ∑ c, f c w) i i z *
        laguerreItoDiffusion (z i)^2) =
    ∑ c, ((∑ i, vectorPartial (f c) i z * laguerreItoDrift n d θ z i) +
      (1/2 : ℝ)*∑ i, vectorSecondPartial (f c) i i z * laguerreItoDiffusion (z i)^2) := by
  simp only [endpoint_vectorPartial_sum n f (fun c => (hf c).differentiable (by norm_num)),
    endpoint_vectorSecondPartial_sum n f hf,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset α))]
  congr 1
  exact Finset.sum_comm

lemma laguerre_endpointSymmetricOccupationTest_eq_sum_Ito_rates (r k : ℕ) (d θ ε δ : ℝ)
    (z : Fin (r+k) → ℝ) :
    ((∑ i, vectorPartial (endpointSymmetricOccupationTest r k ε δ) i z *
        laguerreItoDrift (r+k) d θ z i) +
      (1/2 : ℝ)*∑ i, vectorSecondPartial (endpointSymmetricOccupationTest r k ε δ) i i z *
        laguerreItoDiffusion (z i)^2) =
    ∑ σ : Equiv.Perm (Fin (r+k)),
      ((∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i (z ∘ σ) *
        laguerreItoDrift (r+k) d θ (z ∘ σ) i) +
      (1/2 : ℝ)*∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i (z ∘ σ) *
        laguerreItoDiffusion ((z ∘ σ) i)^2) := by
  unfold endpointSymmetricOccupationTest
  rw [laguerre_endpoint_C2_Ito_rate_sum (r+k) d θ _
    (fun σ => endpoint_C2_comp_perm_contDiff (r+k) _
      (endpointOccupationProductTest_contDiff r k ε δ) σ)]
  apply Finset.sum_congr rfl
  intro σ _
  exact laguerre_endpoint_C2_Ito_rate_comp_perm (r+k) d θ _
    (endpointOccupationProductTest_contDiff r k ε δ) σ z

lemma laguerre_endpointSymmetricOccupationTest_uniform_source_rate_lower
    (r k : ℕ) (d θ δ : ℝ) (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ z : Fin (r+k) → ℝ,
      (∀ i, 0 ≤ z i) → Function.Injective z →
      laguerreTraceDimension r d θ *
        (∑ σ : Equiv.Perm (Fin (r+k)),
          deriv (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ)) *
            endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ)) -
        2 * (∑ σ : Equiv.Perm (Fin (r+k)),
          |endpointClusterSum r (z ∘ σ) * iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (z ∘ σ))| *
            endpointOccupationChi δ (endpointClusterSum r (z ∘ σ)) * endpointOccupationExternal r k δ (z ∘ σ)) -
        ε * (C : ℝ) * (1+∑ i, |laguerreItoDrift (r+k) d θ z i|) ≤
      ((∑ i, vectorPartial (endpointSymmetricOccupationTest r k ε δ) i z *
        laguerreItoDrift (r+k) d θ z i) +
        (1/2 : ℝ)*∑ i, vectorSecondPartial (endpointSymmetricOccupationTest r k ε δ) i i z *
          laguerreItoDiffusion (z i)^2) := by
  obtain ⟨C,hC⟩ := laguerre_endpointOccupationProductTest_uniform_source_rate_lower r k d θ δ hθ hδ
  let N := Fintype.card (Equiv.Perm (Fin (r+k)))
  refine ⟨(N : ℝ≥0)*C,?_⟩
  intro ε hε z hzn hz
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (r+k)))))
    (fun σ _ => hC ε hε (z ∘ σ) (fun i => hzn (σ i)) (hz.comp σ.injective))
  simp_rw [laguerreItoDrift_sum_abs_permutation] at hh
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hh
  rw [laguerre_endpointSymmetricOccupationTest_eq_sum_Ito_rates r k d θ ε δ z]
  simp only [NNReal.coe_mul,NNReal.coe_natCast,N]
  simp only [mul_assoc,← Finset.mul_sum] at hh ⊢
  convert hh using 1
  ring

end LaguerreGeneral.Internal
