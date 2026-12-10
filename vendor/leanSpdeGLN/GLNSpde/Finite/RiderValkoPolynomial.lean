module

public import GLNSpde.Finite.ParticleIto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The additional Rider–Valkó finite polynomial drift in §3.1 of
arXiv:2605.06429v1. Deleted factors give an identity at every spectral
argument. The Brownian coefficient is the same as for the GL branch. -/

@[expose] public section

open scoped BigOperators

namespace GLNSpde

open Draft

/-- Scaling (13) gives immigration (1/(2N)) and preserves its
homogeneous GL drift terms. -/
theorem rvFiniteDrift_scaledRow (ν : ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (n : ℝ)⁻¹ * rvFiniteDrift ν x i =
      glFiniteDrift (-ν) (scaledRow x) i + 1 / (2 * (n : ℝ)) := by
  have h : rvFiniteDrift ν x i = glFiniteDrift (-ν) x i + 1 / 2 := by
    unfold rvFiniteDrift glFiniteDrift
    ring
  rw [h, glFiniteDrift_scaledRow, mul_add]
  simp only [one_div, mul_inv]
  ring

private theorem sum_omitOne_eq (n : ℕ) (x : Fin n → ℝ) (z : ℂ) :
    (∑ i, omitOne x i z) = (n : ℂ) * reversePolynomial x z - z * deriv (reversePolynomial x) z := by
  have h (i : Fin n) : reversePolynomial x z =
      omitOne x i z + z * (-(x i : ℂ) * omitOne x i z) := by
    rw [reversePolynomial_factor x i z]
    ring
  have he : (∑ _ : Fin n, reversePolynomial x z) =
      ∑ i, (omitOne x i z + z * (-(x i : ℂ) * omitOne x i z)) :=
    Finset.sum_congr rfl (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at he
  rw [(hasDerivAt_reversePolynomial x z).deriv, he]
  ring

/-- The finite immigration contribution displayed in §3.1, written as a
polynomial identity so it holds through the zeros. -/
theorem riderValko_polynomial_immigration (n : ℕ) (hn : n ≠ 0) (x : Fin n → ℝ) (z : ℂ) :
    (∑ i, particleDerivative x i z * (1 / (2 * (n : ℂ)))) =
      -(z / 2) * reversePolynomial x z + z ^ 2 / (2 * (n : ℂ)) * deriv (reversePolynomial x) z := by
  simp only [particleDerivative, ← Finset.sum_mul, ← Finset.mul_sum, sum_omitOne_eq]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [hnc]
  ring

/-- The drift of the reverse polynomial for the rescaled Rider–Valkó
particles equals (15) plus the finite immigration correction. -/
theorem riderValko_finite_polynomial_drift (ν : ℝ) (n : ℕ) (hn : n ≠ 0)
    (x : Fin n → ℝ) (z : ℂ) (hx : ∀ i j, i ≠ j → x i = x j → x i = 0) :
    (∑ i, particleDerivative x i z *
      ((glFiniteDrift (-ν) x i + 1 / (2 * (n : ℝ)) : ℝ) : ℂ)) =
      rvDrift ν (reversePolynomial x) z + z ^ 2 / (2 * (n : ℂ)) * deriv (reversePolynomial x) z := by
  push_cast
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [finiteGLDriftIdentity_of_nonzero_distinct (-ν) x hx z, riderValko_polynomial_immigration n hn x z]
  unfold glDrift rvDrift
  push_cast
  ring

end GLNSpde
