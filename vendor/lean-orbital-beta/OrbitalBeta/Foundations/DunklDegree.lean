module

public import OrbitalBeta.Foundations.DunklPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Polynomial Dunkl operators strictly lower total degree whenever their
output is nonzero. The coupling may be any scalar in the coefficient domain. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [DecidableEq σ]

theorem totalDegree_swapDividedDifference_lt_of_ne_zero (i j : σ)
    (p : MvPolynomial σ R) (h : swapDividedDifference i j p ≠ 0) :
    (swapDividedDifference i j p).totalDegree < p.totalDegree := by
  have hij : i ≠ j := by rintro rfl; simp at h
  have hx : (X i-X j : MvPolynomial σ R).totalDegree = 1 :=
    ((isHomogeneous_X R i).sub (isHomogeneous_X R j)).totalDegree (X_sub_X_ne_zero hij)
  have hd := congrArg MvPolynomial.totalDegree (mul_swapDividedDifference i j p)
  rw [totalDegree_mul_of_isDomain (X_sub_X_ne_zero hij) h, hx] at hd
  have hle := totalDegree_sub p (rename (Equiv.swap i j) p)
  have hr : (rename (Equiv.swap i j) p).totalDegree = p.totalDegree :=
    totalDegree_renameEquiv (Equiv.swap i j) p
  rw [hr] at hle
  omega

omit [IsDomain R] in
theorem totalDegree_pderiv_lt_of_ne_zero (i : σ) (p : MvPolynomial σ R)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨d, hd, heq⟩ := (pderiv i p).support.exists_mem_eq_sup
    (by simpa using h) (fun d => d.sum fun _ n => n)
  have hc : p.coeff (d+Finsupp.single i 1) ≠ 0 := by
    intro hc
    have hn := mem_support_iff.mp hd
    rw [coeff_pderiv, hc, zero_mul] at hn
    exact hn rfl
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  have hsum : (d+Finsupp.single i 1).sum (fun _ n => n) =
      d.sum (fun _ n => n)+1 := by
    rw [Finsupp.sum_add_index]
    · simp
    · simp
    · simp
  rw [hsum] at hle
  change (pderiv i p).support.sup (fun d => d.sum fun _ n => n) < p.totalDegree
  rw [heq]
  omega

variable [Fintype σ]

theorem totalDegree_dunklPolynomial_lt_of_ne_zero (κ : R) (i : σ)
    (p : MvPolynomial σ R) (h : dunklPolynomial κ i p ≠ 0) :
    (dunklPolynomial κ i p).totalDegree < p.totalDegree := by
  classical
  have hp : 0 < p.totalDegree := by
    by_contra hp
    have he := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
    rw [he, dunklPolynomial_C] at h
    exact h rfl
  have hd : (pderiv i p).totalDegree < p.totalDegree := by
    by_cases hz : pderiv i p = 0
    · simpa only [hz, totalDegree_zero] using hp
    · exact totalDegree_pderiv_lt_of_ne_zero i p hz
  have hs : (∑ j : σ, swapDividedDifference i j p).totalDegree < p.totalDegree := by
    apply (totalDegree_finsetSum Finset.univ _).trans_lt
    rw [Finset.sup_lt_iff hp]
    intro j _
    by_cases hz : swapDividedDifference i j p = 0
    · simpa only [hz, totalDegree_zero] using hp
    · exact totalDegree_swapDividedDifference_lt_of_ne_zero i j p hz
  rw [dunklPolynomial_apply]
  apply (totalDegree_add _ _).trans_lt
  apply max_lt hd
  exact (totalDegree_mul _ _).trans_lt (by simpa only [totalDegree_C, zero_add] using hs)

end OrbitalBeta.Foundations
