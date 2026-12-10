module
public import CauchyMoments.PseudoJacobiMellin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Real normalized moments of the pseudo-Jacobi kernel

The total real integral helper is kept distinct from the strip-restricted
actual ensemble moment. On the convergence strip its Gamma normalization is
one explicit real polynomial, whose complexification is the previously
constructed whole-line moment polynomial. The final identity connects the
whole-line helper to the Cauchy-weighted half-line Mellin transform.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments
/-- The real Gamma factor in the source's definition preceding equation (33). -/
@[expose] def realMomentGammaFactor (s k : ℝ) : ℝ :=
  Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)

/-- Gamma normalization, kept separate from the choice of a moment function. -/
@[expose] def realGammaNormalizedMoment (s : ℝ) (Q : ℝ → ℝ) (k : ℝ) : ℝ :=
  Q k / realMomentGammaFactor s k

theorem realMomentGammaFactor_pos (s k : ℝ) (hk : -1/2<k) (hsk : k<s-1/2) :
    0 < realMomentGammaFactor s k := by
  exact mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Real form of the polynomial Gamma-shift basis. -/
@[expose] def realGammaMomentBasis (s : ℝ) (j r : ℕ) : ℝ[X] :=
  (ascPochhammer ℝ j).comp (X+C (1/2)) *
    (ascPochhammer ℝ r).comp (C (s-1/2)-X)

theorem realGammaMomentBasis_map (s : ℝ) (j r : ℕ) :
    (realGammaMomentBasis s j r).map Complex.ofRealHom = gammaMomentBasis (s:ℂ) j r := by
  simp [realGammaMomentBasis, gammaMomentBasis, Polynomial.map_comp, ascPochhammer_map]

/-- The literal real beta-transform polynomial for the normalized whole-line
kernel moment. The factor two from reflection has cancelled the beta factor two. -/
@[expose] def pseudoJacobiRealMomentPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ[X] :=
  C ((Real.Gamma (s+((N-1:ℕ):ℝ)))⁻¹) *
    ∑ j ∈ Finset.range ((N-1)+1),
      C ((pseudoJacobiQuadraticKernelPolynomial s N hs).coeff j) *
        realGammaMomentBasis s j ((N-1)-j)

theorem pseudoJacobiRealMomentPolynomial_map (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiRealMomentPolynomial s N hs).map Complex.ofRealHom =
      pseudoJacobiWholeLineMomentPolynomial s N hs := by
  unfold pseudoJacobiRealMomentPolynomial pseudoJacobiWholeLineMomentPolynomial
    pseudoJacobiHalfLineMomentPolynomial betaMomentPolynomial
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, coeff_map,
    realGammaMomentBasis_map, Complex.ofRealHom_eq_coe, Complex.ofReal_inv]
  have hg : Complex.Gamma ((s:ℂ)+((N-1:ℕ):ℂ)) =
      (Real.Gamma (s+((N-1:ℕ):ℝ)) : ℂ) := by
    rw [←Complex.ofReal_natCast, ←Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [hg]
  rw [←mul_assoc, ←C_mul]
  congr 2
  simp only [mul_inv_rev]
  norm_num
  ring

theorem natDegree_pseudoJacobiRealMomentPolynomial_le (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiRealMomentPolynomial s N hs).natDegree ≤ N-1 := by
  rw [←natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective,
    pseudoJacobiRealMomentPolynomial_map]
  exact natDegree_pseudoJacobiWholeLineMomentPolynomial_le s N hs

theorem pseudoJacobiRealMomentPolynomial_eval_map (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℝ) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).eval (k:ℂ) =
      (Complex.ofReal ((pseudoJacobiRealMomentPolynomial s N hs).eval k)) := by
  rw [←pseudoJacobiRealMomentPolynomial_map]
  exact eval_map_apply Complex.ofRealHom k

/-- A total integral helper. Its convergence and relationship to the source's
actual ensemble moment are separate theorems on the valid strip. -/
@[expose] def pseudoJacobiRealKernelMomentIntegral (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℝ) : ℝ :=
  ∫ x : ℝ, |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)

theorem pseudoJacobiKernelMomentIntegrand_ofReal (s : ℝ) (N : ℕ) (hs : 0<s)
    (k x : ℝ) :
    pseudoJacobiKernelMomentIntegrand s N hs (k:ℂ) x =
      Complex.ofReal (|x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) := by
  unfold pseudoJacobiKernelMomentIntegrand
  rw [show (2:ℂ)*(k:ℂ)=((2*k:ℝ):ℂ) by push_cast; rfl,
    ←Complex.ofReal_cpow (abs_nonneg x), ←Complex.ofReal_mul]

theorem integrable_pseudoJacobiRealKernelMomentIntegral_integrand (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℝ) (hk : -1/2<k) (hsk : k<s-1/2) :
    Integrable (fun x : ℝ => |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) := by
  have h := (integrable_pseudoJacobiKernelMoment s N hs (k:ℂ)
    (by simpa using hk) (by simpa using hsk)).re
  simpa only [pseudoJacobiKernelMomentIntegrand_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re] using h

/-- The explicit real polynomial represents the normalized actual whole-line
kernel integral throughout the full convergence strip. -/
theorem normalized_real_pseudoJacobiKernelMoment (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (k : ℝ) (hk : -1/2<k) (hsk : k<s-1/2) :
    (∫ x : ℝ, |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) /
      realMomentGammaFactor s k = (pseudoJacobiRealMomentPolynomial s N hs).eval k := by
  have h := normalized_pseudoJacobiKernelMoment s N hs hN (k:ℂ)
    (by simpa using hk) (by simpa using hsk)
  have hi : (∫ x : ℝ, pseudoJacobiKernelMomentIntegrand s N hs (k:ℂ) x) =
      Complex.ofReal (∫ x : ℝ, |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) := by
    simp_rw [pseudoJacobiKernelMomentIntegrand_ofReal]
    exact integral_complex_ofReal
  have hg : (realMomentGammaFactor s k : ℂ) =
      Complex.Gamma ((k:ℂ)+1/2)*Complex.Gamma ((s:ℂ)-(k:ℂ)-1/2) := by
    unfold realMomentGammaFactor
    rw [Complex.ofReal_mul, ←Complex.Gamma_ofReal, ←Complex.Gamma_ofReal]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, hg]
  rw [hi, pseudoJacobiRealMomentPolynomial_eval_map] at h
  exact h

theorem pseudoJacobiRealKernelMomentIntegral_normalized (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (k : ℝ) (hk : -1/2<k) (hsk : k<s-1/2) :
    realGammaNormalizedMoment s (pseudoJacobiRealKernelMomentIntegral s N hs) k =
      (pseudoJacobiRealMomentPolynomial s N hs).eval k := by
  exact normalized_real_pseudoJacobiKernelMoment s N hs hN k hk hsk

theorem pseudoJacobiRealKernelMomentIntegral_eq_twice_mellin (s : ℝ) (N : ℕ)
    (hs : 0<s) (k : ℝ) :
    pseudoJacobiRealKernelMomentIntegral s N hs k =
      2*cauchyMellinIntegral (s+(N:ℝ)) (2*k) (pseudoJacobiMomentPolynomial s N hs) := by
  rw [pseudoJacobiRealKernelMomentIntegral, real_pseudoJacobiKernelMoment_eq_twice s k N hs]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [pseudoJacobiMomentPolynomial, eval_mul, eval_add, eval_one, eval_pow, eval_X,
    pseudoJacobiKernelDensity]
  ring

end CauchyMoments
end
