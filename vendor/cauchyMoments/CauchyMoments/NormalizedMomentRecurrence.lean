module
public import CauchyMoments.RealMoment
public import CauchyMoments.IntervalRecurrence
public import CauchyMoments.PolynomialUniqueness
public import CauchyMoments.MomentInitialValue
public import CauchyMoments.MomentRecurrence
public import CauchyMoments.EigenvalueMomentReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Gamma normalization of the Cauchy moment recurrence

The two Gamma shifts convert the literal coefficients of equation (28) to
those of equation (33). Every divided Gamma factor is positive on the stated
interval. The generic normalization lemma separates this algebra from the
analytic proof of the recurrence for the actual moment. The source roots below
consume that proved recurrence, establish the global polynomial residual and
exact degree, and transfer equation (33) to the actual ensemble moment.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments
theorem realMomentGammaFactor_shift_up (s k : ℝ) (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*s-2*k-3)*realMomentGammaFactor s (k+1) =
      (2*k+1)*realMomentGammaFactor s k := by
  have ha := Real.Gamma_add_one (show k+1/2 ≠ 0 by linarith)
  have hb := Real.Gamma_add_one (show s-k-3/2 ≠ 0 by linarith)
  have ha' : Real.Gamma (k+1+1/2) = (k+1/2)*Real.Gamma (k+1/2) := by
    rw [show k+1+1/2 = (k+1/2)+1 by ring]
    exact ha
  have hb' : Real.Gamma (s-k-1/2) = (s-k-3/2)*Real.Gamma (s-(k+1)-1/2) := by
    rw [show s-k-1/2 = (s-k-3/2)+1 by ring,
      show s-(k+1)-1/2 = s-k-3/2 by ring]
    exact hb
  unfold realMomentGammaFactor
  rw [ha', hb']
  ring

theorem realMomentGammaFactor_shift_down (s k : ℝ) (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*k-1)*realMomentGammaFactor s (k-1) =
      (2*s-2*k-1)*realMomentGammaFactor s k := by
  have ha := Real.Gamma_add_one (show k-1/2 ≠ 0 by linarith)
  have hb := Real.Gamma_add_one (show s-k-1/2 ≠ 0 by linarith)
  have ha' : Real.Gamma (k+1/2) = (k-1/2)*Real.Gamma (k-1+1/2) := by
    rw [show k+1/2 = (k-1/2)+1 by ring, show k-1+1/2 = k-1/2 by ring]
    exact ha
  have hb' : Real.Gamma (s-(k-1)-1/2) = (s-k-1/2)*Real.Gamma (s-k-1/2) := by
    rw [show s-(k-1)-1/2 = (s-k-1/2)+1 by ring]
    exact hb
  unfold realMomentGammaFactor
  rw [ha', hb']
  ring

/-- Generic algebra in Section 4: the literal recurrence (28) becomes (33)
after Gamma normalization. This lemma does not assert the recurrence for a
particular ensemble moment. -/
theorem normalizedMoment_recurrence_of_rawMoment_recurrence (s : ℝ) (N : ℕ)
    (Q : ℝ → ℝ) (k : ℝ) (hk : 1/2<k) (hsk : k<s-5/2)
    (hrec : (2*k+4)*(4*s^2-(2*k+3)^2)*Q (k+1) -
      2*(2*k+1)*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2)*Q k -
      (2*k+1)*2*k*(2*k-1)*Q (k-1) = 0) :
    (2*k+4)*(2*s+2*k+3)*realGammaNormalizedMoment s Q (k+1) +
      2*k*(2*k+1-2*s)*realGammaNormalizedMoment s Q (k-1) =
      2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2)*realGammaNormalizedMoment s Q k := by
  have hg0 : realMomentGammaFactor s k ≠ 0 :=
    (realMomentGammaFactor_pos s k (by linarith) (by linarith)).ne'
  have hgplus : realMomentGammaFactor s (k+1) ≠ 0 :=
    (realMomentGammaFactor_pos s (k+1) (by linarith) (by linarith)).ne'
  have hgminus : realMomentGammaFactor s (k-1) ≠ 0 :=
    (realMomentGammaFactor_pos s (k-1) (by linarith) (by linarith)).ne'
  have hR : (2*k+4)*(4*s^2-(2*k+3)^2)*realMomentGammaFactor s (k+1) =
      (2*k+1)*realMomentGammaFactor s k*((2*k+4)*(2*s+2*k+3)) := by
    calc
      _ = (2*k+4)*(2*s+2*k+3)*
        ((2*s-2*k-3)*realMomentGammaFactor s (k+1)) := by ring
      _ = _ := by rw [realMomentGammaFactor_shift_up s k hk hsk]; ring
  have hS : -(2*k+1)*2*k*(2*k-1)*realMomentGammaFactor s (k-1) =
      (2*k+1)*realMomentGammaFactor s k*(2*k*(2*k+1-2*s)) := by
    calc
      _ = -(2*k+1)*2*k*((2*k-1)*realMomentGammaFactor s (k-1)) := by ring
      _ = _ := by rw [realMomentGammaFactor_shift_down s k hk hsk]; ring
  have hQ (x : ℝ) (hx : realMomentGammaFactor s x ≠ 0) :
      Q x = realMomentGammaFactor s x*realGammaNormalizedMoment s Q x := by
    simp only [realGammaNormalizedMoment, mul_div_cancel₀ _ hx]
  rw [hQ (k+1) hgplus, hQ k hg0, hQ (k-1) hgminus] at hrec
  have hfactor : (2*k+1)*realMomentGammaFactor s k*
      ((2*k+4)*(2*s+2*k+3)*realGammaNormalizedMoment s Q (k+1) +
        2*k*(2*k+1-2*s)*realGammaNormalizedMoment s Q (k-1) -
        2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2)*realGammaNormalizedMoment s Q k) = 0 := by
    calc
      _ = ((2*k+4)*(4*s^2-(2*k+3)^2)*realMomentGammaFactor s (k+1))*
          realGammaNormalizedMoment s Q (k+1) -
        (2*k+1)*realMomentGammaFactor s k*
          (2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2))*realGammaNormalizedMoment s Q k +
        (-(2*k+1)*2*k*(2*k-1)*realMomentGammaFactor s (k-1))*
          realGammaNormalizedMoment s Q (k-1) := by rw [hR, hS]; ring
      _ = 0 := by convert hrec using 1; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left
    (mul_ne_zero (by linarith) hg0))


theorem pseudoJacobiRealMomentPolynomial_ne_zero (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (hhalf : 1/2<s) : pseudoJacobiRealMomentPolynomial s N hs ≠ 0 := by
  intro h
  have hm := pseudoJacobiRealMomentPolynomial_map s N hs
  rw [h, Polynomial.map_zero] at hm
  exact pseudoJacobiWholeLineMomentPolynomial_ne_zero s N hs hN hhalf hm.symm

/-- Equation (33) for the Gamma-normalized total real kernel integral, proved
by consuming the analytic recurrence (28). -/
theorem pseudoJacobiRealKernelMomentIntegral_normalized_recurrence
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (k : ℝ)
    (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*k+4)*(2*s+2*k+3)*
        realGammaNormalizedMoment s (pseudoJacobiRealKernelMomentIntegral s N hs) (k+1) +
      2*k*(2*k+1-2*s)*
        realGammaNormalizedMoment s (pseudoJacobiRealKernelMomentIntegral s N hs) (k-1) =
      2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2)*
        realGammaNormalizedMoment s (pseudoJacobiRealKernelMomentIntegral s N hs) k := by
  exact normalizedMoment_recurrence_of_rawMoment_recurrence s N _ k hk hsk
    (by simpa only [mul_assoc] using
      pseudoJacobiRealKernelMomentIntegral_recurrence s N hs hs3 k hk hsk)

theorem pseudoJacobiRealMomentPolynomial_recurrence
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (hN : 0<N) (k : ℝ)
    (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*k+4)*(2*s+2*k+3)*(pseudoJacobiRealMomentPolynomial s N hs).eval (k+1) +
      2*k*(2*k+1-2*s)*(pseudoJacobiRealMomentPolynomial s N hs).eval (k-1) =
      2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2)*
        (pseudoJacobiRealMomentPolynomial s N hs).eval k := by
  have h := pseudoJacobiRealKernelMomentIntegral_normalized_recurrence s N hs hs3 k hk hsk
  rw [pseudoJacobiRealKernelMomentIntegral_normalized s N hs hN (k+1)
      (by linarith) (by linarith),
    pseudoJacobiRealKernelMomentIntegral_normalized s N hs hN (k-1)
      (by linarith) (by linarith),
    pseudoJacobiRealKernelMomentIntegral_normalized s N hs hN k
      (by linarith) (by linarith)] at h
  exact h

/-- The source's actual normalized moment polynomial satisfies equation (35)
globally, because its recurrence holds on a positive-length real interval. -/
theorem differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (hN : 0<N) :
    differenceOperator s N (pseudoJacobiRealMomentPolynomial s N hs) = 0 := by
  apply differenceOperator_eq_zero_of_recurrence_on_Ioo s N _
    (a := 1/2) (b := s-5/2) (by linarith)
  intro k hk
  exact pseudoJacobiRealMomentPolynomial_recurrence s N hs hs3 hN k hk.1 hk.2

/-- Exact degree in Lemma 4.1, obtained from the actual recurrence and the
nonzero initial moment rather than assumed as a polynomial hypothesis. -/
theorem natDegree_pseudoJacobiRealMomentPolynomial
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (hN : 0<N) :
    (pseudoJacobiRealMomentPolynomial s N hs).natDegree = N-1 := by
  exact natDegree_eq_of_differenceOperator_eq_zero s N _ hs hN
    (pseudoJacobiRealMomentPolynomial_ne_zero s N hs hN (by linarith))
    (differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero s N hs hs3 hN)

theorem natDegree_pseudoJacobiWholeLineMomentPolynomial
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (hN : 0<N) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).natDegree = N-1 := by
  rw [←pseudoJacobiRealMomentPolynomial_map,
    natDegree_map_eq_of_injective Complex.ofReal_injective]
  exact natDegree_pseudoJacobiRealMomentPolynomial s N hs hs3 hN

/-- Corollary 3.5, equation (33), for the actual sum of eigenvalue moments.
The convergence proofs for all three shifted arguments are internal. -/
theorem cauchyEigenvalueMoment_eq33
    (s : ℝ) (N : ℕ) (hs : 0<s) (hs3 : 3<s) (hN : 0<N) (k : ℝ)
    (hk : 1/2<k) (hsk : k<s-5/2) :
    ((2*k+4)*(2*s+2*k+3):ℝ) *
      (cauchyEigenvalueMoment s N hs ((k+1:ℝ):ℂ)
        (by norm_num; linarith) (by norm_num; linarith) /
        (Complex.Gamma (((k+1:ℝ):ℂ)+1/2)*
          Complex.Gamma ((s:ℂ)-((k+1:ℝ):ℂ)-1/2))) +
      (2*k*(2*k+1-2*s):ℝ) *
      (cauchyEigenvalueMoment s N hs ((k-1:ℝ):ℂ)
        (by norm_num; linarith) (by norm_num; linarith) /
        (Complex.Gamma (((k-1:ℝ):ℂ)+1/2)*
          Complex.Gamma ((s:ℂ)-((k-1:ℝ):ℂ)-1/2))) =
      (2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2):ℝ) *
      (cauchyEigenvalueMoment s N hs (k:ℂ)
        (by norm_num; linarith) (by norm_num; linarith) /
        (Complex.Gamma ((k:ℂ)+1/2)*Complex.Gamma ((s:ℂ)-(k:ℂ)-1/2))) := by
  rw [cauchyEigenvalueMoment_ofReal_normalized s N hs hN (k+1)
      (by linarith) (by linarith),
    cauchyEigenvalueMoment_ofReal_normalized s N hs hN (k-1)
      (by linarith) (by linarith),
    cauchyEigenvalueMoment_ofReal_normalized s N hs hN k
      (by linarith) (by linarith)]
  exact_mod_cast pseudoJacobiRealMomentPolynomial_recurrence s N hs hs3 hN k hk hsk

end CauchyMoments
end
