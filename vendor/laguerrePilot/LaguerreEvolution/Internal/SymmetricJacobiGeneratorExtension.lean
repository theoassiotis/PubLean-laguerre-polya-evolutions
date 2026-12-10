module

public import LaguerreEvolution.Internal.SymmetricC2DividedDifference
public import LaguerreEvolution.Internal.JacobiC2ItoDrift
public import LaguerreGeneral.Internal.FinitePairSums
import Mathlib.Tactic

/-! A globally continuous generator extension for actual globally C² symmetric tests.
It agrees with the source operator at distinct-coordinate states. At collisions it uses
explicit Hadamard divided differences, rather than the totalized source fractions. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def symmetricJacobiGeneratorExtension (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, 2 * x i * (1 - x i) * vectorSecondPartial f i i x) +
    2 * θ * (∑ i, (a - (a + b) * x i) * vectorPartial f i x) +
      4 * θ * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        symmetricC2DividedDifference f i j x)

lemma symmetricJacobiGeneratorExtension_continuous (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (symmetricJacobiGeneratorExtension n a b θ f) := by
  unfold symmetricJacobiGeneratorExtension
  apply Continuous.add
  · apply Continuous.add
    · apply continuous_finsetSum
      intro i _
      exact ((continuous_const.mul (continuous_apply i)).mul
        (continuous_const.sub (continuous_apply i))).mul (vectorSecondPartial_continuous f hf i i)
    · apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      exact (continuous_const.sub (continuous_const.mul (continuous_apply i))).mul
        (vectorPartial_continuous f hf i)
  · apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact symmetricC2DividedDifference_continuous f hf i j

lemma symmetricC2Interaction_pair_sum (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      x i * (1 - x i) * vectorPartial f i x / (x i - x j)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        symmetricC2DividedDifference f i j x := by
  rw [sum_erase_eq_sum_lt_pair_generic]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [symmetricC2DividedDifference_eq_div f hf hsym i j hij x (hx.ne hij)]
  rw [show x j - x i = -(x i - x j) by ring, div_neg]
  ring

lemma symmetricJacobiGeneratorExtension_eq_coordinate_rate (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    symmetricJacobiGeneratorExtension n a b θ f x =
      (∑ i, vectorPartial f i x * jacobiItoDrift n a b θ x i) +
        ∑ i, 2 * x i * (1 - x i) * vectorSecondPartial f i i x := by
  have hrow (i : Fin n) : vectorPartial f i x * jacobiItoDrift n a b θ x i =
      2 * θ * ((a - (a + b) * x i) * vectorPartial f i x) +
        4 * θ * (∑ j ∈ Finset.univ.erase i,
          x i * (1 - x i) * vectorPartial f i x / (x i - x j)) := by
    unfold jacobiItoDrift
    simp only [Finset.mul_sum, mul_add]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    symmetricC2Interaction_pair_sum n f hf hsym x hx]
  unfold symmetricJacobiGeneratorExtension
  ring

lemma symmetricJacobiGeneratorExtension_eq_source (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    symmetricJacobiGeneratorExtension n a b θ f x = jacobiGeneratorExpr n a b θ f x := by
  have hp (i : Fin n) : partialExpr n i f = vectorPartial f i := by
    funext y
    exact partialExpr_eq_fderiv_single n f y
      (hf.differentiable (by norm_num)).differentiableAt i
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdp (i : Fin n) : ContDiff ℝ 1 (vectorPartial f i) := hd.clm_apply contDiff_const
  have hpp (i : Fin n) : partialExpr n i (partialExpr n i f) x =
      vectorSecondPartial f i i x := by
    rw [hp, vectorSecondPartial_eq_iterated n f hf]
    exact partialExpr_eq_fderiv_single n _ x
      ((hdp i).differentiable (by norm_num)).differentiableAt i
  rw [symmetricJacobiGeneratorExtension_eq_coordinate_rate n a b θ f hf hsym x hx]
  simp only [jacobiGeneratorExpr, hpp]
  simp only [hp, jacobiItoDrift, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symmetricJacobiGeneratorExtension_eq_ito_rate (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    symmetricJacobiGeneratorExtension n a b θ f x =
      (∑ i, vectorPartial f i x * jacobiItoDrift n a b θ x i) +
        (1 / 2 : ℝ) * (∑ i, vectorSecondPartial f i i x * jacobiItoDiffusion (x i) ^ 2) :=
  (symmetricJacobiGeneratorExtension_eq_source n a b θ f hf hsym x hx).trans
    (jacobi_C2_ito_drift n a b θ f hf x hxcube).symm

lemma symmetricJacobiGeneratorExtension_bounded_on_cube (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
      |symmetricJacobiGeneratorExtension n a b θ f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (symmetricJacobiGeneratorExtension_continuous n a b θ f hf).abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

end LaguerreGeneral.Internal
