module

public import LaguerreEvolution.Internal.SymmetricC2DividedDifference
public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.JacobiC2ItoDrift
public import LaguerreGeneral.Internal.FinitePairSums
import Mathlib.Tactic

/-! Explicit continuous Hadamard extension of the literal Laguerre generator.
Source agreement requires distinct coordinates; actual square-root Itô agreement
also retains nonnegativity. The collision values are genuine divided differences. -/

@[expose] public section
open Set MeasureTheory
open scoped BigOperators
namespace LaguerreGeneral.Internal

noncomputable def symmetricLaguerreC2InteractionNumerator {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i * vectorPartial f i x -
    x j * vectorPartial f j x

noncomputable def symmetricLaguerreC2DividedDifference {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  coordinateHadamardQuotient (symmetricLaguerreC2InteractionNumerator f i j) i j x

lemma symmetricLaguerreC2InteractionNumerator_contDiff {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    ContDiff ℝ 1 (symmetricLaguerreC2InteractionNumerator f i j) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hp (k : Fin n) : ContDiff ℝ 1 (vectorPartial f k) := hd.clm_apply contDiff_const
  exact ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).mul (hp i)).sub
    ((contDiff_apply ℝ (fun _ : Fin n => ℝ) j).mul (hp j))

lemma symmetricLaguerreC2InteractionNumerator_eq_zero {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) (hx : x i = x j) :
    symmetricLaguerreC2InteractionNumerator f i j x = 0 := by
  have hp := vectorPartial_eq_of_permutation_symmetry f (hf.of_le (by norm_num))
    hsym i j hij x hx
  simp [symmetricLaguerreC2InteractionNumerator, hx, hp]

lemma symmetricLaguerreC2DividedDifference_continuous {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    Continuous (symmetricLaguerreC2DividedDifference f i j) :=
  coordinateHadamardQuotient_continuous _
    (symmetricLaguerreC2InteractionNumerator_contDiff f hf i j) i j

lemma symmetricLaguerreC2DividedDifference_mul {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) :
    symmetricLaguerreC2InteractionNumerator f i j x =
      (x i - x j) * symmetricLaguerreC2DividedDifference f i j x :=
  coordinateHadamardQuotient_mul _ (symmetricLaguerreC2InteractionNumerator_contDiff f hf i j)
    i j hij (symmetricLaguerreC2InteractionNumerator_eq_zero f hf hsym i j hij) x

lemma symmetricLaguerreC2DividedDifference_eq_div {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) (hx : x i ≠ x j) :
    symmetricLaguerreC2DividedDifference f i j x =
      (x i * vectorPartial f i x -
        x j * vectorPartial f j x) / (x i - x j) :=
  coordinateHadamardQuotient_eq_div _ (symmetricLaguerreC2InteractionNumerator_contDiff f hf i j)
    i j hij (symmetricLaguerreC2InteractionNumerator_eq_zero f hf hsym i j hij) x hx



lemma symmetricLaguerreC2DividedDifference_on_diagonal {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (i j : Fin n) (x : Fin n → ℝ) (hx : x i=x j) :
    symmetricLaguerreC2DividedDifference f i j x =
      (1/2 : ℝ)*fderiv ℝ (symmetricLaguerreC2InteractionNumerator f i j) x
        (coordinateDifferenceDirection i j) :=
  coordinateHadamardQuotient_on_diagonal _ i j x hx

noncomputable def symmetricLaguerreGeneratorExtension (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, 2*x i*vectorSecondPartial f i i x) +
    θ*d*(∑ i, vectorPartial f i x) +
      4*θ*(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        symmetricLaguerreC2DividedDifference f i j x)

lemma symmetricLaguerreGeneratorExtension_continuous (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (symmetricLaguerreGeneratorExtension n d θ f) := by
  unfold symmetricLaguerreGeneratorExtension
  apply Continuous.add
  · apply Continuous.add
    · exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_apply i)).mul
        (vectorSecondPartial_continuous f hf i i)
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ => vectorPartial_continuous f hf i)
  · apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact symmetricLaguerreC2DividedDifference_continuous f hf i j

lemma symmetricLaguerreC2Interaction_pair_sum (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ)=f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, x i*vectorPartial f i x/(x i-x j)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        symmetricLaguerreC2DividedDifference f i j x := by
  rw [sum_erase_eq_sum_lt_pair_generic]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [symmetricLaguerreC2DividedDifference_eq_div f hf hsym i j hij x (hx.ne hij)]
  rw [show x j-x i= -(x i-x j) by ring,div_neg]
  ring

lemma symmetricLaguerreGeneratorExtension_eq_coordinate_rate (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ)=f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    symmetricLaguerreGeneratorExtension n d θ f x =
      (∑ i, vectorPartial f i x*laguerreItoDrift n d θ x i) +
        ∑ i, 2*x i*vectorSecondPartial f i i x := by
  have hrow (i : Fin n) : vectorPartial f i x*laguerreItoDrift n d θ x i =
      θ*d*vectorPartial f i x + 4*θ*(∑ j ∈ Finset.univ.erase i,
        x i*vectorPartial f i x/(x i-x j)) := by
    unfold laguerreItoDrift
    simp only [Finset.mul_sum,mul_add]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    symmetricLaguerreC2Interaction_pair_sum n f hf hsym x hx]
  unfold symmetricLaguerreGeneratorExtension
  ring

lemma symmetricLaguerreGeneratorExtension_eq_source (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ)=f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    symmetricLaguerreGeneratorExtension n d θ f x = laguerreGeneratorExpr n d θ f x := by
  have hp (i : Fin n) : partialExpr n i f=vectorPartial f i := by
    funext y
    exact partialExpr_eq_fderiv_single n f y
      (hf.differentiable (by norm_num)).differentiableAt i
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdp (i : Fin n) : ContDiff ℝ 1 (vectorPartial f i) := hd.clm_apply contDiff_const
  have hpp (i : Fin n) : partialExpr n i (partialExpr n i f) x=vectorSecondPartial f i i x := by
    rw [hp,vectorSecondPartial_eq_iterated n f hf]
    exact partialExpr_eq_fderiv_single n _ x ((hdp i).differentiable (by norm_num)).differentiableAt i
  rw [symmetricLaguerreGeneratorExtension_eq_coordinate_rate n d θ f hf hsym x hx]
  simp only [laguerreGeneratorExpr,hpp]
  simp only [hp,laguerreItoDrift,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symmetricLaguerreGeneratorExtension_eq_ito_rate (n : ℕ) (d θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ)=f x)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hxn : ∀ i, 0 ≤ x i) :
    symmetricLaguerreGeneratorExtension n d θ f x =
      (∑ i, vectorPartial f i x*laguerreItoDrift n d θ x i) +
        (1/2 : ℝ)*(∑ i, vectorSecondPartial f i i x*laguerreItoDiffusion (x i)^2) := by
  rw [symmetricLaguerreGeneratorExtension_eq_coordinate_rate n d θ f hf hsym x hx]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [laguerreItoDiffusion_sq _ (hxn _)]
  ring

lemma symmetricLaguerreGeneratorExtension_bounded_on_box (n : ℕ) (d θ R : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : Fin n → ℝ) (fun _ => R),
      |symmetricLaguerreGeneratorExtension n d θ f x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (symmetricLaguerreGeneratorExtension_continuous n d θ f hf).abs.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

lemma symmetricLaguerreGeneratorExtension_bounded_on_trace_cap (n : ℕ) (d θ R : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → laguerreTrace n x ≤ R →
      |symmetricLaguerreGeneratorExtension n d θ f x| ≤ C := by
  obtain ⟨C,hCn,hC⟩ := symmetricLaguerreGeneratorExtension_bounded_on_box n d θ R f hf
  refine ⟨C,hCn,?_⟩
  intro x hxn hR
  exact hC x ⟨hxn,fun i => (laguerreTrace_coordinate_le n x hxn i).trans hR⟩

end LaguerreGeneral.Internal
