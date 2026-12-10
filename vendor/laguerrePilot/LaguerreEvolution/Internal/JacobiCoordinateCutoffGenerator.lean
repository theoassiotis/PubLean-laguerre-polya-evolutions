module

public import LaguerreEvolution.Internal.JacobiCoordinateCutoffTest
public import LaguerreEvolution.Internal.JacobiDriftRegularization
public import LaguerreEvolution.Internal.JacobiC2ItoDrift
import Mathlib.Tactic

/-! A continuous generator extension for the literal nonsymmetric coordinate
tests. The drift cutoff is smaller than their open zero region. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def jacobiCoordinateCutoffGenerator (n : ℕ) (a b θ δ : ℝ) (i : Fin n)
    (z : Fin n → ℝ) : ℝ :=
  (∑ j, vectorPartial (jacobiCoordinateCutoffTest n δ i) j z *
    jacobiDriftRegularization n a b θ (δ/4) z j) +
  ∑ j, 2*z j*(1-z j)*vectorSecondPartial (jacobiCoordinateCutoffTest n δ i) j j z

lemma jacobiCoordinateCutoffGenerator_continuous (n : ℕ) (a b θ δ : ℝ)
    (hδ : 0 < δ) (i : Fin n) :
    Continuous (jacobiCoordinateCutoffGenerator n a b θ δ i) := by
  have hf := jacobiCoordinateCutoffTest_contDiff n δ i
  unfold jacobiCoordinateCutoffGenerator
  apply Continuous.add
  · apply continuous_finsetSum
    intro j _
    exact (vectorPartial_continuous _ hf j).mul
      (jacobiDriftRegularization_lipschitz n a b θ (δ/4) (by positivity) j).continuous
  · apply continuous_finsetSum
    intro j _
    exact ((continuous_const.mul (continuous_apply j)).mul
      (continuous_const.sub (continuous_apply j))).mul
      (vectorSecondPartial_continuous _ hf j j)

lemma jacobiCoordinateCutoffGenerator_eq_source_rate (n : ℕ) (a b θ δ : ℝ)
    (hδ : 0 < δ) (i : Fin n) (z : Fin n → ℝ)
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    jacobiCoordinateCutoffGenerator n a b θ δ i z =
      (∑ j, vectorPartial (jacobiCoordinateCutoffTest n δ i) j z * jacobiItoDrift n a b θ z j) +
      (1/2 : ℝ)*(∑ j, vectorSecondPartial (jacobiCoordinateCutoffTest n δ i) j j z *
        jacobiItoDiffusion (z j)^2) := by
  classical
  have hvariance (j : Fin n) : jacobiItoDiffusion (z j)^2 = 4*z j*(1-z j) :=
    jacobiItoDiffusion_sq (z j) ⟨hz.1 j,hz.2 j⟩
  by_cases hgap : ∀ j k, j ≠ k → δ/4 ≤ |z j-z k|
  · unfold jacobiCoordinateCutoffGenerator
    simp only [jacobiDriftRegularization_eq_source n a b θ (δ/4) (by positivity) z hz hgap,
      hvariance,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  · push Not at hgap
    obtain ⟨j,k,hjk,hsmall⟩ := hgap
    have hzero := jacobiCoordinateCutoffTest_zero_jets_of_small n δ hδ i z j k hjk
      (by linarith only [hsmall,hδ])
    simp only [jacobiCoordinateCutoffGenerator,hzero.2.1,hzero.2.2,zero_mul,mul_zero,
      Finset.sum_const_zero,add_zero]

lemma jacobiCoordinateCutoffGenerator_eq_source_generator (n : ℕ) (a b θ δ : ℝ)
    (hδ : 0 < δ) (i : Fin n) (z : Fin n → ℝ)
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    jacobiCoordinateCutoffGenerator n a b θ δ i z =
      jacobiGeneratorExpr n a b θ (jacobiCoordinateCutoffTest n δ i) z := by
  rw [jacobiCoordinateCutoffGenerator_eq_source_rate n a b θ δ hδ i z hz]
  exact jacobi_C2_ito_drift n a b θ _ (jacobiCoordinateCutoffTest_contDiff n δ i) z hz

lemma jacobiCoordinateCutoffGenerator_eq_drift_of_separated (n : ℕ) (a b θ δ : ℝ)
    (hδ : 0 < δ) (i : Fin n) (z : Fin n → ℝ)
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hgap : ∀ j k, j ≠ k → δ ≤ |z j-z k|) :
    jacobiCoordinateCutoffGenerator n a b θ δ i z = jacobiItoDrift n a b θ z i := by
  classical
  have hjet := jacobiCoordinateCutoffTest_coordinate_jets n δ hδ i z hgap
  rw [jacobiCoordinateCutoffGenerator_eq_source_rate n a b θ δ hδ i z hz]
  simp only [hjet.2.1,hjet.2.2,zero_mul,Finset.sum_const_zero,mul_zero,add_zero,
    ite_mul,one_mul,zero_mul]
  simp

end LaguerreGeneral.Internal
