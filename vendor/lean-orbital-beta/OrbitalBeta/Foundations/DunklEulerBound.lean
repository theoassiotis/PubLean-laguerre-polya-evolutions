module

public import OrbitalBeta.Foundations.DunklEuler
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A quantitative polynomial Dunkl Euler estimate. At nonnegative real
coupling the reflection term has the correct sign at a coefficient of
maximum absolute value. This gives a parameter-independent inverse-degree
bound on homogeneous polynomials, without an analytic kernel assumption. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual Euler sum of the polynomial Dunkl operators. -/
def dunklEulerSum {R : Type*} [CommRing R] [IsDomain R] (κ : R)
    (q : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i : σ, X i*dunklPolynomial κ i q

theorem coeff_dunklEulerSum {R : Type*} [CommRing R] [IsDomain R]
    (κ : R) (q : MvPolynomial σ R) (d : σ →₀ ℕ) :
    2*(dunklEulerSum κ q).coeff d =
      2*((∑ i : σ, (d i : R))*q.coeff d)+
        κ*(∑ i : σ,∑ j : σ, (q.coeff d-(rename (Equiv.swap i j) q).coeff d)) := by
  have h := congrArg (fun p : MvPolynomial σ R => p.coeff d) (dunklPolynomial_euler κ q)
  simpa only [dunklEulerSum, two_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_C_mul, coeff_polynomialEuler, coeff_sum, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply] using h

/-- The coefficient sup bound of the Dunkl Euler sum controls every
coefficient of a positive-degree homogeneous polynomial by its degree.
The estimate is independent of the nonnegative coupling. -/
theorem degree_mul_abs_coeff_le_of_dunklEulerSum_bound
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 0 < n)
    (q : MvPolynomial σ ℝ) (hq : q.IsHomogeneous n)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ d, |(dunklEulerSum κ q).coeff d| ≤ C)
    (e : σ →₀ ℕ) : (n : ℝ)* |q.coeff e| ≤ C := by
  by_cases hz : q = 0
  · simp only [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, abs_zero, mul_zero]
    exact hC
  obtain ⟨d, hd, hmax⟩ := exists_max_abs_coeff q hz
  have hdn : d.degree = n := by
    by_contra hne
    exact hd (hq.coeff_eq_zero hne)
  have hsumd : (∑ i : σ, (d i : ℝ)) = (n : ℝ) := by
    have hs : (∑ i : σ, d i) = n := by rwa [Finsupp.degree_eq_sum] at hdn
    exact_mod_cast hs
  have hs (i j : σ) :
      0 ≤ q.coeff d*(q.coeff d-(rename (Equiv.swap i j) q).coeff d) := by
    rw [coeff_rename_swap]
    have hb := hmax (d.mapDomain (Equiv.swap i j))
    have hh : q.coeff d*q.coeff (d.mapDomain (Equiv.swap i j)) ≤ q.coeff d*q.coeff d := calc
      _ ≤ |q.coeff d*q.coeff (d.mapDomain (Equiv.swap i j))| := le_abs_self _
      _ = |q.coeff d| * |q.coeff (d.mapDomain (Equiv.swap i j))| := abs_mul _ _
      _ ≤ |q.coeff d| * |q.coeff d| := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := by rw [← sq, sq_abs, sq]
    nlinarith
  have href : 0 ≤ q.coeff d*(∑ i : σ,∑ j : σ,
      (q.coeff d-(rename (Equiv.swap i j) q).coeff d)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hs i j
  have he := coeff_dunklEulerSum κ q d
  rw [hsumd] at he
  have he' := congrArg (fun x : ℝ => q.coeff d*x) he
  have hk := mul_nonneg hκ href
  have hprod : (n : ℝ)*(q.coeff d*q.coeff d) ≤ q.coeff d*(dunklEulerSum κ q).coeff d := by
    nlinarith
  have hupp : q.coeff d*(dunklEulerSum κ q).coeff d ≤ |q.coeff d| * C := calc
    _ ≤ |q.coeff d*(dunklEulerSum κ q).coeff d| := le_abs_self _
    _ = |q.coeff d| * |(dunklEulerSum κ q).coeff d| := abs_mul _ _
    _ ≤ |q.coeff d| * C := mul_le_mul_of_nonneg_left (hbound d) (abs_nonneg _)
  have hcpos : 0 < |q.coeff d| := abs_pos.mpr hd
  have hsq : q.coeff d*q.coeff d = |q.coeff d| * |q.coeff d| := by
    rw [← sq, ← sq, sq_abs]
  have hcancel : (n : ℝ)* |q.coeff d| ≤ C := by
    apply (mul_le_mul_iff_left₀ hcpos).mp
    nlinarith [hprod.trans hupp]
  exact (mul_le_mul_of_nonneg_left (hmax e) (by exact_mod_cast hn.le : 0 ≤ (n : ℝ))).trans hcancel

theorem abs_coeff_le_div_of_dunklEulerSum_bound
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 0 < n)
    (q : MvPolynomial σ ℝ) (hq : q.IsHomogeneous n)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ d, |(dunklEulerSum κ q).coeff d| ≤ C)
    (e : σ →₀ ℕ) : |q.coeff e| ≤ C/(n : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr
  simpa only [mul_comm] using
    degree_mul_abs_coeff_le_of_dunklEulerSum_bound κ hκ n hn q hq C hC hbound e

/-- The same estimate with an explicitly identified right-hand side. -/
theorem abs_coeff_le_div_of_dunklEulerSum_eq
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 0 < n)
    (q r : MvPolynomial σ ℝ) (hq : q.IsHomogeneous n) (hr : dunklEulerSum κ q = r)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ d, |r.coeff d| ≤ C)
    (e : σ →₀ ℕ) : |q.coeff e| ≤ C/(n : ℝ) :=
  abs_coeff_le_div_of_dunklEulerSum_bound κ hκ n hn q hq C hC
    (fun d => by simpa only [hr] using hbound d) e

end OrbitalBeta.Foundations
