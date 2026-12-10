module

public import OrbitalBeta.Foundations.DunklEulerBound
public import OrbitalBeta.Foundations.DunklComplexKernel

/-! Quantitative Dunkl Euler estimates for complex polynomial coefficients
at a nonnegative REAL coupling. A maximal coefficient is paired with its
complex conjugate, so the actual reflection contribution is nonnegative. -/
@[expose] public section
noncomputable section
open MvPolynomial ComplexConjugate
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A coefficient norm bound on the actual complex polynomial Euler sum
controls every homogeneous coefficient with the inverse-degree constant.
The coupling remains real and nonnegative; q may have arbitrary complex
coefficients. Nonnegativity of C follows from the supplied norm bound. -/
theorem degree_mul_norm_coeff_le_of_dunklEulerSum_bound
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 0 < n)
    (q : MvPolynomial σ ℂ) (hq : q.IsHomogeneous n)
    (C : ℝ) (hbound : ∀ d, ‖(dunklEulerSum (κ : ℂ) q).coeff d‖ ≤ C)
    (e : σ →₀ ℕ) : (n : ℝ)*‖q.coeff e‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg ((dunklEulerSum (κ : ℂ) q).coeff 0)).trans (hbound 0)
  by_cases hz : q = 0
  · simpa only [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, norm_zero, mul_zero] using hC
  obtain ⟨d,hd,hmax⟩ := exists_max_norm_coeff q hz
  have hdn : d.degree = n := by
    by_contra hne
    exact hd (hq.coeff_eq_zero hne)
  have hsumd : (∑ i : σ, (d i : ℂ)) = (n : ℂ) := by
    have hs : (∑ i : σ, d i) = n := by rwa [Finsupp.degree_eq_sum] at hdn
    exact_mod_cast hs
  have hs (i j : σ) : 0 ≤ (conj (q.coeff d)*
      (q.coeff d-(rename (Equiv.swap i j) q).coeff d)).re := by
    rw [coeff_rename_swap]
    have hb := hmax (d.mapDomain (Equiv.swap i j))
    have hh : (conj (q.coeff d)*q.coeff (d.mapDomain (Equiv.swap i j))).re ≤ ‖q.coeff d‖^2 := calc
      _ ≤ ‖conj (q.coeff d)*q.coeff (d.mapDomain (Equiv.swap i j))‖ := Complex.re_le_norm _
      _ = ‖q.coeff d‖*‖q.coeff (d.mapDomain (Equiv.swap i j))‖ := by
        simp only [norm_mul, Complex.norm_conj]
      _ ≤ ‖q.coeff d‖*‖q.coeff d‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by ring
    rw [mul_sub, Complex.sub_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have href : 0 ≤ (conj (q.coeff d)*(∑ i : σ, ∑ j : σ,
      (q.coeff d-(rename (Equiv.swap i j) q).coeff d))).re := by
    simp_rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hs i j
  have he := coeff_dunklEulerSum (κ : ℂ) q d
  rw [hsumd] at he
  have hec : (2 : ℂ)*(conj (q.coeff d)*(dunklEulerSum (κ : ℂ) q).coeff d) =
      Complex.ofReal (2*(n : ℝ)*‖q.coeff d‖^2)+
        (κ : ℂ)*(conj (q.coeff d)*(∑ i : σ, ∑ j : σ,
          (q.coeff d-(rename (Equiv.swap i j) q).coeff d))) := by
    calc
      _ = conj (q.coeff d)*(2*(dunklEulerSum (κ : ℂ) q).coeff d) := by ring
      _ = conj (q.coeff d)*(2*((n : ℂ)*q.coeff d)+
          (κ : ℂ)*(∑ i : σ, ∑ j : σ,
            (q.coeff d-(rename (Equiv.swap i j) q).coeff d))) := congrArg (fun x : ℂ => conj (q.coeff d)*x) he
      _ = Complex.ofReal (2*(n : ℝ))*(conj (q.coeff d)*q.coeff d)+
          (κ : ℂ)*(conj (q.coeff d)*(∑ i : σ, ∑ j : σ,
            (q.coeff d-(rename (Equiv.swap i j) q).coeff d))) := by push_cast; ring
      _ = _ := by rw [Complex.conj_mul']; push_cast; ring
  have heR := congrArg Complex.re hec
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at heR
  have htwo (x : ℂ) : ((2 : ℂ)*x).re = 2*x.re := by simp [Complex.mul_re]
  rw [htwo] at heR
  have hprod : (n : ℝ)*‖q.coeff d‖^2 ≤
      (conj (q.coeff d)*(dunklEulerSum (κ : ℂ) q).coeff d).re := by
    have hk := mul_nonneg hκ href
    nlinarith
  have hupp : (conj (q.coeff d)*(dunklEulerSum (κ : ℂ) q).coeff d).re ≤ ‖q.coeff d‖*C := calc
    _ ≤ ‖conj (q.coeff d)*(dunklEulerSum (κ : ℂ) q).coeff d‖ := Complex.re_le_norm _
    _ = ‖q.coeff d‖*‖(dunklEulerSum (κ : ℂ) q).coeff d‖ := by
      simp only [norm_mul, Complex.norm_conj]
    _ ≤ ‖q.coeff d‖*C := mul_le_mul_of_nonneg_left (hbound d) (norm_nonneg _)
  have hcpos : 0 < ‖q.coeff d‖ := norm_pos_iff.mpr hd
  have hcancel : (n : ℝ)*‖q.coeff d‖ ≤ C := by
    apply (mul_le_mul_iff_left₀ hcpos).mp
    nlinarith [hprod.trans hupp]
  exact (mul_le_mul_of_nonneg_left (hmax e)
    (by exact_mod_cast hn.le : 0 ≤ (n : ℝ))).trans hcancel

/-- The explicit inverse-degree coefficient bound. -/
theorem norm_coeff_le_div_of_dunklEulerSum_bound
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 0 < n)
    (q : MvPolynomial σ ℂ) (hq : q.IsHomogeneous n)
    (C : ℝ) (hbound : ∀ d, ‖(dunklEulerSum (κ : ℂ) q).coeff d‖ ≤ C)
    (e : σ →₀ ℕ) : ‖q.coeff e‖ ≤ C/(n : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr
  simpa only [mul_comm] using
    degree_mul_norm_coeff_le_of_dunklEulerSum_bound κ hκ n hn q hq C hbound e

/-- The same estimate with an explicitly identified actual Euler right side. -/
theorem norm_coeff_le_div_of_dunklEulerSum_eq
    (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) (hn : 0 < n)
    (q r : MvPolynomial σ ℂ) (hq : q.IsHomogeneous n)
    (hr : dunklEulerSum (κ : ℂ) q = r)
    (C : ℝ) (hbound : ∀ d, ‖r.coeff d‖ ≤ C)
    (e : σ →₀ ℕ) : ‖q.coeff e‖ ≤ C/(n : ℝ) :=
  norm_coeff_le_div_of_dunklEulerSum_bound κ hκ n hn q hq C
    (fun d => by simpa only [hr] using hbound d) e

end OrbitalBeta.Foundations
