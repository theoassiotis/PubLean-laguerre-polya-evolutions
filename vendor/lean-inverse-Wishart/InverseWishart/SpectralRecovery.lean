module

public import InverseWishart.SmallParticleExpectation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Consequences of positive corners and the coordinate recovery in Sections 3, 4 and 7. -/

@[expose] public section

open scoped BigOperators Classical Topology ENNReal
open Filter MeasureTheory Set

namespace InverseWishart

theorem measurableSet_positiveHermitian (hW : FiniteWeylFormula) (N : ℕ) :
    MeasurableSet (positiveHermitian N) := by
  have he := (hW N).1
  simp only [positiveHermitian, ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp he)

theorem finiteInverseWishart_ae_positive (hW : FiniteWeylFormula) (ν : ℝ) (N : ℕ) :
    ∀ᵐ A ∂finiteInverseWishart ν N, A ∈ positiveHermitian N := by
  rw [ae_iff]
  change finiteInverseWishart ν N (positiveHermitian N)ᶜ = 0
  unfold finiteInverseWishart normalize
  rw [Measure.smul_apply, withDensity_apply _ (measurableSet_positiveHermitian hW N).compl]
  rw [show (∫⁻ A in (positiveHermitian N)ᶜ,
      ENNReal.ofReal (inverseWishartWeight ν A) ∂hermitianLebesgue N) = 0 by
    apply setLIntegral_eq_zero (measurableSet_positiveHermitian hW N).compl
    intro A hA
    change ENNReal.ofReal (inverseWishartWeight ν A) = 0
    have hnot : A ∉ positiveHermitian N := hA
    rw [inverseWishartWeight, ite_eq_right hnot, ENNReal.ofReal_zero]]
  simp

theorem inverseWishart_ae_positiveInfinite (hW : FiniteWeylFormula) {ν : ℝ}
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M) :
    ∀ᵐ A ∂(M : Measure InfiniteHermitian), A ∈ positiveInfiniteHermitian := by
  rw [show (fun A => A ∈ positiveInfiniteHermitian) =
      (fun A => ∀ n, corner (n + 1) A ∈ positiveHermitian (n + 1)) from rfl, ae_all_iff]
  intro n
  have h := finiteInverseWishart_ae_positive hW ν (n + 1)
  rw [← hM n] at h
  exact (ae_map_iff (continuous_corner (n + 1)).measurable.aemeasurable
    (measurableSet_positiveHermitian hW (n + 1))).mp h

private theorem positive_corner_all {A : InfiniteHermitian} (hA : A ∈ positiveInfiniteHermitian)
    (N : ℕ) : corner N A ∈ positiveHermitian N := by
  cases N with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact hA n

theorem alphaPlusAt_nonneg (N : ℕ) (A : InfiniteHermitian) (i : ℕ) :
    0 ≤ alphaPlusAt N A i := by
  unfold alphaPlusAt
  split
  · exact div_nonneg (le_max_right ..) (Nat.cast_nonneg _)
  · exact le_rfl

theorem antitone_alphaPlusAt (N : ℕ) (A : InfiniteHermitian) :
    Antitone (alphaPlusAt N A) := by
  intro i j hij
  by_cases hj : j < N
  · have hi := lt_of_le_of_lt hij hj
    rw [alphaPlusAt, alphaPlusAt, dite_eq_left hi, dite_eq_left hj]
    exact div_le_div_of_nonneg_right (max_le_max
      ((corner N A).property.eigenvalues₀_antitone (by exact hij)) le_rfl) (Nat.cast_nonneg _)
  · rw [alphaPlusAt, dite_eq_right hj]
    exact alphaPlusAt_nonneg N A i

theorem alphaMinus_eq_zero_of_positive_recovery {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) {ω : Omega} (hω : Recovers A ω) (i : ℕ) :
    alphaMinus ω i = 0 := by
  have hf (N : ℕ) : alphaMinusAt N A i = 0 := by
    unfold alphaMinusAt
    split
    · rw [max_eq_right (neg_nonpos.mpr (positive_corner_all hA N _).le), zero_div]
    · rfl
  apply tendsto_nhds_unique (hω.2.1 i)
  simpa only [hf] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem alphaPlusAt_eq_scaledCorner_of_positive {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) {N : ℕ} (i : Fin N) :
    alphaPlusAt N A i.val = scaledCornerEigenvalues N A i := by
  unfold alphaPlusAt scaledCornerEigenvalues
  rw [dite_eq_left i.isLt, max_eq_left (positive_corner_all hA N i).le]

theorem traceAt_eq_sum_alphaPlusAt {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) (N : ℕ) :
    traceAt N A = ∑ i ∈ Finset.range N, alphaPlusAt N A i := by
  rw [← Fin.sum_univ_eq_sum_range (alphaPlusAt N A), traceAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact (alphaPlusAt_eq_scaledCorner_of_positive hA i).symm

theorem squareTraceAt_eq_sum_alphaPlusAt_sq {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) (N : ℕ) :
    squareTraceAt N A = ∑ i ∈ Finset.range N, (alphaPlusAt N A i)^2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (alphaPlusAt N A i)^2), squareTraceAt,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [alphaPlusAt_eq_scaledCorner_of_positive hA i, scaledCornerEigenvalues, div_pow]

/-- Finite recovered normalized traces bound the total positive spectral mass. -/
theorem summable_alphaPlus_of_positive_recovery {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) {ω : Omega} (hω : Recovers A ω) :
    Summable (alphaPlus ω) ∧ (∑' i, alphaPlus ω i) ≤ gamma1 ω := by
  have hbound (k : ℕ) : (∑ i ∈ Finset.range k, alphaPlus ω i) ≤ gamma1 ω := by
    have hlim : Tendsto (fun N => ∑ i ∈ Finset.range k, alphaPlusAt N A i) atTop
        (𝓝 (∑ i ∈ Finset.range k, alphaPlus ω i)) :=
      tendsto_finsetSum _ (fun i _ => hω.1 i)
    apply le_of_tendsto_of_tendsto hlim hω.2.2.1
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [traceAt_eq_sum_alphaPlusAt hA N]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
      (fun i _ _ => alphaPlusAt_nonneg N A i)
  refine ⟨summable_of_sum_range_le ω.property.2.2.1 hbound, ?_⟩
  exact Real.tsum_le_of_sum_range_le ω.property.2.2.1 hbound

end InverseWishart
