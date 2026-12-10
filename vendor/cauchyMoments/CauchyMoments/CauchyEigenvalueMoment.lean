/- Complex expectation and polynomiality of the labeled Cauchy eigenvalue moments. -/
module
public import CauchyMoments.CauchyEigenvalueEnsemble
public import CauchyMoments.PseudoJacobiMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Actual complex moments of the labeled eigenvalue ensemble

The moment constructor retains the source convergence strip and integrates
the literal sum of two absolute eigenvalue powers against the normalized
Vandermonde density. Pair domination by the positive kernel proves the
unbounded complex statistic identity. Null coordinate hyperplanes justify
the factored test, with no pointwise convention imposed at zero.
The Hermitian matrix spectral pushforward remains a separate theorem.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

private theorem finite_square_le_kernel (s : ℝ) (N : ℕ) (hs : 0<s) (i : Fin N) (x : ℝ) :
    (pseudoJacobiFinitePolynomial s N hs i).eval x ^2 ≤
      pseudoJacobiFiniteNorm s N hs i*(pseudoJacobiKernelPolynomial s N hs).eval x := by
  have hi : (pseudoJacobiFiniteNorm s N hs i)⁻¹*
      (pseudoJacobiFinitePolynomial s N hs i).eval x ^2 ≤
      (pseudoJacobiKernelPolynomial s N hs).eval x := by
    simp only [pseudoJacobiKernelPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow]
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    exact mul_nonneg (inv_nonneg.mpr (pseudoJacobiFiniteNorm_pos s N hs j).le) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hi (pseudoJacobiFiniteNorm_pos s N hs i).le
  simpa only [←mul_assoc, mul_inv_cancel₀ (pseudoJacobiFiniteNorm_pos s N hs i).ne', one_mul] using hh

private theorem abs_pair_le_kernel (s : ℝ) (N : ℕ) (hs : 0<s) (i j : Fin N) (x : ℝ) :
    |(pseudoJacobiFinitePolynomial s N hs i).eval x*
      (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x| ≤
      (pseudoJacobiFiniteNorm s N hs i+pseudoJacobiFiniteNorm s N hs j)*
        pseudoJacobiKernelDensity s N hs x := by
  have hi := finite_square_le_kernel s N hs i x
  have hj := finite_square_le_kernel s N hs j x
  have hp : |(pseudoJacobiFinitePolynomial s N hs i).eval x*
      (pseudoJacobiFinitePolynomial s N hs j).eval x| ≤
      (pseudoJacobiFiniteNorm s N hs i+pseudoJacobiFiniteNorm s N hs j)*
        (pseudoJacobiKernelPolynomial s N hs).eval x := by
    have ha : |(pseudoJacobiFinitePolynomial s N hs i).eval x*
        (pseudoJacobiFinitePolynomial s N hs j).eval x| ≤
        (pseudoJacobiFinitePolynomial s N hs i).eval x^2+
          (pseudoJacobiFinitePolynomial s N hs j).eval x^2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg ((pseudoJacobiFinitePolynomial s N hs i).eval x-
        (pseudoJacobiFinitePolynomial s N hs j).eval x),
        sq_nonneg ((pseudoJacobiFinitePolynomial s N hs i).eval x+
          (pseudoJacobiFinitePolynomial s N hs j).eval x)]
    nlinarith
  rw [abs_mul, abs_of_pos (cauchyWeight_pos _ _)]
  have hm := mul_le_mul_of_nonneg_right hp (cauchyWeight_pos (s+(N:ℝ)) x).le
  simpa only [pseudoJacobiKernelDensity, mul_assoc] using hm

private theorem weight_continuous (A : ℝ) : Continuous (cauchyWeight A) := by
  unfold cauchyWeight
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    left
    positivity

theorem integrable_complex_pseudoJacobi_pair_of_kernel (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : ℝ → ℂ) (hg : AEStronglyMeasurable g)
    (hgi : Integrable (fun x : ℝ => g x*(pseudoJacobiKernelDensity s N hs x:ℂ)))
    (i j : Fin N) :
    Integrable (fun x : ℝ => g x*((
      (pseudoJacobiFinitePolynomial s N hs i).eval x*
      (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x:ℝ):ℂ)) := by
  have hp : Continuous (fun x : ℝ =>
      (pseudoJacobiFinitePolynomial s N hs i).eval x*
      (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x) :=
    (((pseudoJacobiFinitePolynomial s N hs i).continuous).mul
      (pseudoJacobiFinitePolynomial s N hs j).continuous).mul (weight_continuous _)
  apply (hgi.norm.const_mul (pseudoJacobiFiniteNorm s N hs i+pseudoJacobiFiniteNorm s N hs j)).mono'
  · exact hg.mul (Complex.continuous_ofReal.comp hp).aestronglyMeasurable
  · filter_upwards [] with x
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pseudoJacobiKernelDensity_nonneg s N hs x)]
    have hb := mul_le_mul_of_nonneg_left (abs_pair_le_kernel s N hs i j x) (norm_nonneg (g x))
    simpa only [abs_mul, mul_assoc, mul_left_comm] using hb

private theorem integrable_complex_statistic_of_pairs (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : ℝ → ℂ)
    (hpair : ∀ i j : Fin N, Integrable (fun x : ℝ => g x*((
      (pseudoJacobiFinitePolynomial s N hs i).eval x*
      (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x:ℝ):ℂ))) :
    Integrable (fun x : Fin N → ℝ => (∑ a : Fin N, g (x a))*(cauchyEigenvalueDensity s N hs x:ℂ)) := by
  apply Integrable.re_im_iff.mp
  constructor
  · have hr (i j : Fin N) : Integrable (fun x : ℝ => (g x).re*(
        (pseudoJacobiFinitePolynomial s N hs i).eval x*
        (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
      have h := (hpair i j).re
      convert! h using 1
      funext x
      simp
    have h := integrable_statistic_cauchyEigenvalueDensity s N hs (fun x => (g x).re) hr
    convert! h using 1
    funext x
    simp
  · have hi (i j : Fin N) : Integrable (fun x : ℝ => (g x).im*(
        (pseudoJacobiFinitePolynomial s N hs i).eval x*
        (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
      have h := (hpair i j).im
      convert! h using 1
      funext x
      simp
    have h := integrable_statistic_cauchyEigenvalueDensity s N hs (fun x => (g x).im) hi
    convert! h using 1
    funext x
    simp

theorem integral_complex_statistic_cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : ℝ → ℂ) (hg : AEStronglyMeasurable g)
    (hgi : Integrable (fun x : ℝ => g x*(pseudoJacobiKernelDensity s N hs x:ℂ))) :
    (∫ x : Fin N → ℝ, (∑ a : Fin N,g (x a))*(cauchyEigenvalueDensity s N hs x:ℂ)) =
      ∫ x : ℝ,g x*(pseudoJacobiKernelDensity s N hs x:ℂ) := by
  have hp := integrable_complex_pseudoJacobi_pair_of_kernel s N hs g hg hgi
  have hstat := integrable_complex_statistic_of_pairs s N hs g hp
  apply Complex.ext
  · have hL := integral_re hstat
    have hR := integral_re hgi
    simp only [RCLike.re_eq_complex_re] at hL hR
    rw [←hL, ←hR]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_sum]
    have hr (i j : Fin N) : Integrable (fun x : ℝ => (g x).re*(
        (pseudoJacobiFinitePolynomial s N hs i).eval x*
        (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
      convert! (hp i j).re using 1
      funext x
      simp
    convert! integral_statistic_cauchyEigenvalueDensity s N hs (fun x => (g x).re) hr using 1
  · have hL := integral_im hstat
    have hR := integral_im hgi
    simp only [RCLike.im_eq_complex_im] at hL hR
    rw [←hL, ←hR]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.im_sum]
    have hi (i j : Fin N) : Integrable (fun x : ℝ => (g x).im*(
        (pseudoJacobiFinitePolynomial s N hs i).eval x*
        (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
      convert! (hp i j).im using 1
      funext x
      simp
    convert! integral_statistic_cauchyEigenvalueDensity s N hs (fun x => (g x).im) hi using 1

@[expose] def cauchyMomentTest (k : ℂ) (x : ℝ) : ℂ :=
  ((|x|:ℝ):ℂ)^(2*k)*(1+(x:ℂ)^2)

theorem measurable_cauchyMomentTest (k : ℂ) : Measurable (cauchyMomentTest k) := by
  apply measurable_of_continuousOn_compl_singleton (0:ℝ)
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hp := (Complex.continuousAt_ofReal_cpow_const |x| (2*k)
    (Or.inr (abs_ne_zero.mpr hx))).comp continuous_abs.continuousAt
  exact hp.mul (by fun_prop)

private theorem momentTest_kernel_eq (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ) (x : ℝ) :
    cauchyMomentTest k x*(pseudoJacobiKernelDensity s N hs x:ℂ) =
      pseudoJacobiKernelMomentIntegrand s N hs k x := by
  simp only [cauchyMomentTest, pseudoJacobiKernelMomentIntegrand, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  ring

theorem integrable_momentTest_kernel (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (fun x : ℝ => cauchyMomentTest k x*(pseudoJacobiKernelDensity s N hs x:ℂ)) := by
  simp_rw [momentTest_kernel_eq]
  exact integrable_pseudoJacobiKernelMoment s N hs k hk hsk

theorem cauchyMomentTest_eq_sum_of_ne_zero (k : ℂ) (x : ℝ) (hx : x ≠ 0) :
    cauchyMomentTest k x = ((|x|:ℝ):ℂ)^(2*k+2)+((|x|:ℝ):ℂ)^(2*k) := by
  have ha : ((|x|:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)
  rw [Complex.cpow_add _ _ ha, Complex.cpow_ofNat]
  have he : (((|x|:ℝ):ℂ)^2)=(x:ℂ)^2 := by
    rw [←Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [he]
  unfold cauchyMomentTest
  ring

private theorem ae_momentStatistic_eq (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ) :
    (fun x : Fin N → ℝ => (∑ a : Fin N,
      (((|x a|:ℝ):ℂ)^(2*k+2)+((|x a|:ℝ):ℂ)^(2*k)))*
        (cauchyEigenvalueDensity s N hs x:ℂ)) =ᵐ[volume]
    (fun x : Fin N → ℝ => (∑ a : Fin N,cauchyMomentTest k (x a))*
        (cauchyEigenvalueDensity s N hs x:ℂ)) := by
  have he : ∀ᵐ x : Fin N → ℝ, ∀ a : Fin N,x a ≠ 0 := by
    apply ae_all_iff.mpr
    intro a
    exact Measure.ae_eval_ne (fun _ : Fin N => (volume : Measure ℝ)) a 0
  filter_upwards [he] with x hx
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact (cauchyMomentTest_eq_sum_of_ne_zero k (x a) (hx a)).symm

/-- The actual sum of absolute eigenvalue moments on its convergence strip. -/
@[expose] def cauchyEigenvalueMoment (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (_hk : -1/2<k.re) (_hsk : k.re<s-1/2) : ℂ :=
  ∫ x : Fin N → ℝ, (∑ a : Fin N,
    (((|x a|:ℝ):ℂ)^(2*k+2)+((|x a|:ℝ):ℂ)^(2*k)))*
      (cauchyEigenvalueDensity s N hs x:ℂ)

theorem integrable_cauchyEigenvalueMoment (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (fun x : Fin N → ℝ => (∑ a : Fin N,
      (((|x a|:ℝ):ℂ)^(2*k+2)+((|x a|:ℝ):ℂ)^(2*k)))*
        (cauchyEigenvalueDensity s N hs x:ℂ)) := by
  have hp := integrable_complex_pseudoJacobi_pair_of_kernel s N hs (cauchyMomentTest k)
    (measurable_cauchyMomentTest k).aestronglyMeasurable
    (integrable_momentTest_kernel s N hs k hk hsk)
  exact (integrable_complex_statistic_of_pairs s N hs (cauchyMomentTest k) hp).congr
    (ae_momentStatistic_eq s N hs k).symm

theorem cauchyEigenvalueMoment_eq_kernel (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s N hs k hk hsk =
      ∫ x : ℝ,pseudoJacobiKernelMomentIntegrand s N hs k x := by
  unfold cauchyEigenvalueMoment
  rw [integral_congr_ae (ae_momentStatistic_eq s N hs k),
    integral_complex_statistic_cauchyEigenvalueDensity s N hs (cauchyMomentTest k)
      (measurable_cauchyMomentTest k).aestronglyMeasurable
      (integrable_momentTest_kernel s N hs k hk hsk)]
  simp_rw [momentTest_kernel_eq]

theorem normalized_cauchyEigenvalueMoment (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s N hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)) =
      (pseudoJacobiWholeLineMomentPolynomial s N hs).eval k := by
  rw [cauchyEigenvalueMoment_eq_kernel]
  exact normalized_pseudoJacobiKernelMoment s N hs hN k hk hsk

theorem exists_polynomial_normalized_cauchyEigenvalueMoment (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X], q.natDegree≤N-1 ∧ ∀ k : ℂ,
      ∀ (hk : -1/2<k.re) (hsk : k.re<s-1/2),
      cauchyEigenvalueMoment s N hs k hk hsk /
        (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact ⟨pseudoJacobiWholeLineMomentPolynomial s N hs,
    natDegree_pseudoJacobiWholeLineMomentPolynomial_le s N hs,
    normalized_cauchyEigenvalueMoment s N hs hN⟩

end CauchyMoments
end
