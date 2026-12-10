/- Determinant integrals for finite orthogonal ensembles. -/
module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Finite orthogonal ensemble integrals

The weight and functions in these generic results must satisfy the displayed
pair integrability and orthogonality assumptions. The proofs expand the actual
determinants and use finite-dimensional Fubini; applications to a named ensemble
must establish these assumptions from its concrete functions and weight.
The permutation count is the labeled-space normalization factor.
-/

public section
noncomputable section
open MeasureTheory Finset
namespace CauchyMoments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] def evaluationDeterminant (f : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  Matrix.det (fun i j => f i (x j))

private theorem det_square_weight_expansion (f : ι → ℝ → ℝ) (w : ℝ → ℝ) (x : ι → ℝ) :
    (evaluationDeterminant f x)^2 * ∏ i, w (x i) =
    ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ)) *
      ∏ i, (f (σ i) (x i) * f (τ i) (x i) * w (x i)) := by
  unfold evaluationDeterminant
  rw [Matrix.det_apply' (fun i j => f i (x j))]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem integrable_det_square_weight (f : ι → ℝ → ℝ) (w : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => f i x * f j x * w x)) :
    Integrable (fun x : ι → ℝ => (evaluationDeterminant f x)^2 * ∏ i, w (x i)) := by
  have h : Integrable (fun x : ι → ℝ =>
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ)) *
      ∏ i, (f (σ i) (x i) * f (τ i) (x i) * w (x i))) := by
    apply integrable_finsetSum
    intro σ hσ
    apply integrable_finsetSum
    intro τ hτ
    exact (Integrable.fintype_prod (fun i => hint (σ i) (τ i))).const_mul _
  exact h.congr (Filter.Eventually.of_forall (fun x =>
    (det_square_weight_expansion f w x).symm))

private theorem pairProduct_integral (f : ι → ℝ → ℝ) (w : ℝ → ℝ)
    (h : ι → ℝ) (σ τ : Equiv.Perm ι)
    (horth : ∀ i j, (∫ x : ℝ, f i x*f j x*w x) = if i=j then h i else 0) :
    (∫ x : ι → ℝ, ∏ i, f (σ i) (x i)*f (τ i) (x i)*w (x i)) =
      if σ=τ then ∏ i, h i else 0 := by
  rw [integral_fintype_prod_volume_eq_prod (fun i x => f (σ i) x*f (τ i) x*w x)]
  simp_rw [horth]
  split_ifs with heq
  · subst τ
    simp only [ite_true]
    exact Equiv.prod_comp σ h
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hc
      push Not at hc
      exact heq (Equiv.ext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi, ite_false]

theorem integral_det_square_weight (f : ι → ℝ → ℝ) (w : ℝ → ℝ) (h : ι → ℝ)
    (hint : ∀ i j, Integrable (fun x => f i x*f j x*w x))
    (horth : ∀ i j, (∫ x : ℝ, f i x*f j x*w x) = if i=j then h i else 0) :
    (∫ x : ι → ℝ, (evaluationDeterminant f x)^2*∏ i, w (x i)) =
      (Fintype.card (Equiv.Perm ι) : ℝ)*∏ i, h i := by
  simp_rw [det_square_weight_expansion]
  rw [integral_finsetSum]
  · calc
      _ = ∑ _σ : Equiv.Perm ι, ∏ i, h i := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [integral_finsetSum]
        · simp_rw [integral_const_mul, pairProduct_integral f w h _ _ horth]
          rw [Finset.sum_eq_single σ]
          · simp only [ite_true]
            have hs : (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign σ : ℤ):ℝ)) = 1 := by
              rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
              simp
            rw [hs, one_mul]
          · intro τ _ ht
            simp only [Ne.symm ht, ite_false, mul_zero]
          · simp
        · intro τ _
          exact (Integrable.fintype_prod (fun i => hint (σ i) (τ i))).const_mul _
      _ = _ := by simp
  · intro σ _
    apply integrable_finsetSum
    intro τ _
    exact (Integrable.fintype_prod (fun i => hint (σ i) (τ i))).const_mul _

private theorem exists_perm_disagree_away (σ τ : Equiv.Perm ι) (hne : σ ≠ τ) (a : ι) :
    ∃ i, i ≠ a ∧ σ i ≠ τ i := by
  by_contra hc
  push Not at hc
  have he : ∀ i, σ i = τ i := by
    intro i
    by_cases hi : i=a
    · subst i
      by_contra hna
      obtain ⟨j,hj⟩ := τ.surjective (σ a)
      have hja : j ≠ a := by
        intro heq
        subst j
        exact hna hj.symm
      have hs : σ j = σ a := (hc j hja).trans hj
      exact hja (σ.injective hs)
    · exact hc i hi
  exact hne (Equiv.ext he)

private theorem marked_product (g : ℝ → ℝ) (v : ι → ℝ → ℝ) (a : ι) (x : ι → ℝ) :
    g (x a)*∏ i, v i (x i) =
      ∏ i, (if i=a then g (x i)*v i (x i) else v i (x i)) := by
  simp_rw [show ∀ i, (if i=a then g (x i)*v i (x i) else v i (x i)) =
    (if i=a then g (x i) else 1)*v i (x i) from by intro i; split_ifs <;> simp]
  rw [Finset.prod_mul_distrib]
  simp

private theorem markedPair_integral (f : ι → ℝ → ℝ) (w g : ℝ → ℝ)
    (h : ι → ℝ) (σ τ : Equiv.Perm ι) (a : ι)
    (hn : ∀ i, h i ≠ 0)
    (horth : ∀ i j, (∫ x : ℝ, f i x*f j x*w x) = if i=j then h i else 0) :
    (∫ x : ι → ℝ, g (x a)*∏ i, f (σ i) (x i)*f (τ i) (x i)*w (x i)) =
      if σ=τ then ((∫ x : ℝ, g x*(f (σ a) x*f (σ a) x*w x))/h (σ a))*∏ i,h i else 0 := by
  simp_rw [marked_product g (fun i x => f (σ i) x*f (τ i) x*w x) a]
  rw [integral_fintype_prod_volume_eq_prod (fun i x =>
    if i=a then g x*(f (σ i) x*f (τ i) x*w x) else f (σ i) x*f (τ i) x*w x)]
  split_ifs with heq
  · subst τ
    have hfactor : ∀ i, (∫ x : ℝ, if i=a then g x*(f (σ i) x*f (σ i) x*w x)
        else f (σ i) x*f (σ i) x*w x) =
        if i=a then (∫ x : ℝ, g x*(f (σ a) x*f (σ a) x*w x)) else h (σ i) := by
      intro i
      by_cases hi : i=a
      · subst i; simp
      · simp only [hi, ite_false, horth, ite_true]
    simp_rw [hfactor]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [ite_true]
    have hh : (∏ i ∈ Finset.univ.erase a, if i=a then
        (∫ x : ℝ, g x*(f (σ a) x*f (σ a) x*w x)) else h (σ i)) =
        ∏ i ∈ Finset.univ.erase a, h (σ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [hh, ← Equiv.prod_comp σ h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    field_simp [hn]
  · obtain ⟨i,hia,hi⟩ := exists_perm_disagree_away σ τ heq a
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hia, ite_false, horth, hi]

private theorem integrable_markedPair (f : ι → ℝ → ℝ) (w g : ℝ → ℝ)
    (σ τ : Equiv.Perm ι) (a : ι)
    (hint : ∀ i j, Integrable (fun x => f i x*f j x*w x))
    (hgint : ∀ i j, Integrable (fun x => g x*(f i x*f j x*w x))) :
    Integrable (fun x : ι → ℝ => g (x a)*∏ i, f (σ i) (x i)*f (τ i) (x i)*w (x i)) := by
  simp_rw [marked_product g (fun i x => f (σ i) x*f (τ i) x*w x) a]
  apply Integrable.fintype_prod (f := fun i x =>
    if i=a then g x*(f (σ i) x*f (τ i) x*w x) else f (σ i) x*f (τ i) x*w x)
  intro i
  by_cases hi : i=a
  · simpa only [hi, ite_true] using hgint (σ a) (τ a)
  · simpa only [hi, ite_false] using hint (σ i) (τ i)

theorem integrable_statistic_det_square_weight (f : ι → ℝ → ℝ) (w g : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun x => f i x*f j x*w x))
    (hgint : ∀ i j, Integrable (fun x => g x*(f i x*f j x*w x))) :
    Integrable (fun x : ι → ℝ =>
      (∑ a,g (x a))*((evaluationDeterminant f x)^2*∏ i,w (x i))) := by
  simp_rw [det_square_weight_expansion, Finset.sum_mul, Finset.mul_sum]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro σ _
  apply integrable_finsetSum
  intro τ _
  have hi := (integrable_markedPair f w g σ τ a hint hgint).const_mul
    (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ))
  apply hi.congr
  filter_upwards [] with x
  ring

theorem integral_statistic_det_square_weight (f : ι → ℝ → ℝ) (w g : ℝ → ℝ)
    (h : ι → ℝ) (hn : ∀ i, h i ≠ 0)
    (hint : ∀ i j, Integrable (fun x => f i x*f j x*w x))
    (hgint : ∀ i j, Integrable (fun x => g x*(f i x*f j x*w x)))
    (horth : ∀ i j, (∫ x : ℝ, f i x*f j x*w x) = if i=j then h i else 0) :
    (∫ x : ι → ℝ, (∑ a, g (x a))*((evaluationDeterminant f x)^2*∏ i,w (x i))) =
      ((Fintype.card (Equiv.Perm ι):ℝ)*∏ i,h i)*
        ∑ i, (∫ x : ℝ, g x*(f i x*f i x*w x))/h i := by
  simp_rw [det_square_weight_expansion]
  have hex (x : ι → ℝ) :
      (∑ a, g (x a))*(∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ))*
        ∏ i,f (σ i) (x i)*f (τ i) (x i)*w (x i)) =
      ∑ a, ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ))*
        (g (x a)*∏ i,f (σ i) (x i)*f (τ i) (x i)*w (x i)) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  simp_rw [hex]
  have hterm (a : ι) (σ τ : Equiv.Perm ι) :=
    (integrable_markedPair f w g σ τ a hint hgint).const_mul
      (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ))
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun σ _ =>
    integrable_finsetSum _ (fun τ _ => hterm a σ τ)))]
  simp_rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hterm _ σ τ)),
    integral_finsetSum _ (fun τ _ => hterm _ _ τ), integral_const_mul,
    markedPair_integral f w g h _ _ _ hn horth]
  have hsig (σ : Equiv.Perm ι) :
      (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign σ : ℤ):ℝ)) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hsum (a : ι) (σ : Equiv.Perm ι) :
    (∑ τ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ):ℝ)*((Equiv.Perm.sign τ : ℤ):ℝ))*
      (if σ=τ then ((∫ x : ℝ,g x*(f (σ a) x*f (σ a) x*w x))/h (σ a))*∏ i,h i else 0)) =
      ((∫ x : ℝ,g x*(f (σ a) x*f (σ a) x*w x))/h (σ a))*∏ i,h i := by
    rw [Finset.sum_eq_single σ]
    · simp only [ite_true, hsig, one_mul]
    · intro τ _ ht
      simp only [Ne.symm ht, ite_false, mul_zero]
    · simp
  simp_rw [hsum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hreindex (σ : Equiv.Perm ι) :
    (∑ a, (∫ x : ℝ,g x*(f (σ a) x*f (σ a) x*w x))/h (σ a)) =
      ∑ i, (∫ x : ℝ,g x*(f i x*f i x*w x))/h i := Equiv.sum_comp σ (fun i => (∫ x : ℝ, g x*(f i x*f i x*w x))/h i)
  simp_rw [hreindex]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end CauchyMoments
end
