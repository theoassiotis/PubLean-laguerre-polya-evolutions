/- Hahn identification for every strictly positive real parameter. -/
module
public import CauchyMoments.MomentHahnIdentification
public import CauchyMoments.RationalKernel
public import CauchyMoments.ScaledMoment
public import CauchyMoments.GammaPrefactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# All-positive parameter extension of the eigenvalue Hahn identity

The actual normalized moment polynomial is multiplied by the positive
scale `h_0(s+N) * Gamma(s+N-1)`. The scaled coefficients are proved rational
on the strictly positive real parameter carrier, by finite formulas and
actual norm recurrences. The correspondingly scaled Hahn coefficients are
also rational. The checked equality on `s>3` extends coefficientwise by a
polynomial identity; the positive scale is then cancelled internally.

No holomorphic integral dependence or complex-parameter ensemble is assumed.
The final eigenvalue moment theorem retains the original complex convergence
strip. The Hermitian matrix spectral pushforward remains separate.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem pseudoJacobiRealMomentPolynomial_eq_realHahn_of_three_lt
    (s : ℝ) (n : ℕ) (hs : 0<s) (hs3 : 3<s) :
    pseudoJacobiRealMomentPolynomial s (n+1) hs =
      C ((-1:ℝ)^n*(s*(2*s+((n:ℝ)+1)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n:ℝ)+1)+1/2))))*
          realHahnPolynomial s hs n := by
  let p := pseudoJacobiRealMomentPolynomial s (n+1) hs
  have hc := eq_C_eval_zero_div_mul_realHahnPolynomial s hs n p
    (differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero s (n+1) hs hs3 (by omega))
  have hscl := pseudoJacobiRealMomentPolynomial_eval_zero_div_hahnScale s hs (by linarith) n
  change p.eval 0/hahnScale s hs n=_ at hscl
  have hsquare : (-1:ℝ)^n*(-1:ℝ)^n=1 := by rw [←mul_pow]; norm_num
  have hsign : (-1:ℝ)^n≠0 := pow_ne_zero _ (by norm_num)
  have hscale : hahnScale s hs n≠0 := (hahnScale_pos s hs n).ne'
  have hr : p.eval 0/(realHahnPolynomial s hs n).eval 0 =
      (-1:ℝ)^n*(p.eval 0/hahnScale s hs n) := by
    rw [realHahnPolynomial_eval_zero]
    field_simp
    rw [←pow_two] at hsquare
    rw [hsquare, mul_one]
  rw [hr, hscl] at hc
  exact hc

private theorem complexification_realHahn_scalar (s : ℝ) (hs : 0<s) (n : ℕ) (c : ℝ) :
    (C ((-1:ℝ)^n*c)*realHahnPolynomial s hs n).map Complex.ofRealHom =
      C (Complex.I^n*Complex.ofReal c)*
        (continuousHahn s hs n).comp (C (-Complex.I)*(X+1)) := by
  rw [Polynomial.map_mul, Polynomial.map_C, continuousHahn_moment_variable,
    ←mul_assoc, ←C_mul]
  congr 2
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  rw [show Complex.I^n*(c:ℂ)*Complex.I^n=(Complex.I^n)^2*(c:ℂ) by ring,
    ←pow_mul, Nat.mul_comm n 2, pow_mul, Complex.I_sq]

theorem rationalPolynomialOnPositive_scaledMomentPolynomial (n : ℕ) :
    RationalPolynomialOnPositive (fun s : PositiveParameter =>
      C (pseudoJacobiMomentScale s.val n s.property)*
        pseudoJacobiRealMomentPolynomial s.val (n+1) s.property) := by
  have hK := (rationalPolynomialOnPositive_pseudoJacobiScaledKernelPolynomial (n+1) (by omega)).contract
    2 (by omega)
  have ht (j : ℕ) : RationalPolynomialOnPositive (fun s : PositiveParameter =>
      C (((pseudoJacobiScaledKernelPolynomial (n+1) (by omega) s).contract 2).coeff j)*
        realGammaMomentBasis s.val j (n-j)) :=
    (RationalPolynomialOnPositive.C (hK j)).mul
      (rationalPolynomialOnPositive_realGammaMomentBasis j (n-j))
  have heq : (fun s : PositiveParameter =>
      C (pseudoJacobiMomentScale s.val n s.property)*
        pseudoJacobiRealMomentPolynomial s.val (n+1) s.property) =
      (fun s : PositiveParameter => ∑ j ∈ Finset.range (n+1),
        C (((pseudoJacobiScaledKernelPolynomial (n+1) (by omega) s).contract 2).coeff j)*
          realGammaMomentBasis s.val j (n-j)) := by
    funext s
    exact scaled_pseudoJacobiRealMomentPolynomial_eq_sum s.val n s.property
  rw [heq]
  exact RationalPolynomialOnPositive.finset_sum (Finset.range (n+1)) _ (fun j _ => ht j)

theorem rationalOnPositive_scaledHahnCoefficient (n : ℕ) :
    RationalOnPositive (fun s : PositiveParameter =>
      s.val*(2*s.val+((n+1:ℕ):ℝ)) /
        ((s.val+((n+1:ℕ):ℝ)-1)*(2*s.val+2*((n+1:ℕ):ℝ)-1))) := by
  have hp := RationalOnPositive.parameter
  have hN := RationalOnPositive.const ((n+1:ℕ):ℝ)
  have h2 := RationalOnPositive.const 2
  have h1 := RationalOnPositive.const 1
  have hn := hp.mul ((h2.mul hp).add hN)
  have hd := ((hp.add hN).sub h1).mul (((h2.mul hp).add (h2.mul hN)).sub h1)
  apply hn.div hd
  intro s
  have hs := s.property
  have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
  push_cast
  exact mul_ne_zero (by linarith) (by linarith)

theorem rationalPolynomialOnPositive_scaledRealHahnPolynomial (n : ℕ) :
    RationalPolynomialOnPositive (fun s : PositiveParameter =>
      C ((-1:ℝ)^n*(s.val*(2*s.val+((n+1:ℕ):ℝ)) /
        ((s.val+((n+1:ℕ):ℝ)-1)*(2*s.val+2*((n+1:ℕ):ℝ)-1))))*
          realHahnPolynomial s.val s.property n) := by
  exact (RationalPolynomialOnPositive.C
    ((rationalOnPositive_scaledHahnCoefficient n).const_mul ((-1:ℝ)^n))).mul
      (rationalPolynomialOnPositive_realHahnPolynomial n)

/-- The normalized actual moment polynomial has the Hahn form for every
strictly positive real parameter, by rational coefficient continuation. -/
theorem pseudoJacobiRealMomentPolynomial_eq_realHahn_of_pos
    (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiRealMomentPolynomial s (n+1) hs =
      C ((-1:ℝ)^n*(s*(2*s+((n+1:ℕ):ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2))))*
          realHahnPolynomial s hs n := by
  have heq := RationalPolynomialOnPositive.eq_of_eq_above_three
    (rationalPolynomialOnPositive_scaledMomentPolynomial n)
    (rationalPolynomialOnPositive_scaledRealHahnPolynomial n) (by
      intro t ht
      have hlarge := pseudoJacobiRealMomentPolynomial_eq_realHahn_of_three_lt t.val n t.property ht
      simp only [Nat.cast_add, Nat.cast_one] at *
      rw [hlarge,←mul_assoc,←C_mul]
      congr 2
      have hc := pseudoJacobiMomentScale_regularHahn_coefficient t.val n t.property
      simp only [Nat.cast_add, Nat.cast_one] at hc
      calc
        _ = (-1:ℝ)^n*(pseudoJacobiMomentScale t.val n t.property*
          (t.val*(2*t.val+((n:ℝ)+1))/(2*Real.sqrt Real.pi*Real.Gamma (t.val+((n:ℝ)+1)+1/2)))) := by ring
        _ = _ := by rw [hc])
  have h := heq ⟨s,hs⟩
  apply mul_left_cancel₀ (show C (pseudoJacobiMomentScale s n hs) ≠ (0:ℝ[X]) by
    exact fun hc => (pseudoJacobiMomentScale_ne_zero s n hs) (C_injective (hc.trans (map_zero C).symm)))
  calc
    _ = _ := h
    _ = C (pseudoJacobiMomentScale s n hs)*
        (C ((-1:ℝ)^n*(s*(2*s+((n+1:ℕ):ℝ)) /
          (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2))))*
            realHahnPolynomial s hs n) := by
      rw [←mul_assoc,←C_mul]
      congr 2
      have hc := pseudoJacobiMomentScale_regularHahn_coefficient s n hs
      calc
        _ = (-1:ℝ)^n*(pseudoJacobiMomentScale s n hs*
          (s*(2*s+((n+1:ℕ):ℝ))/(2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2)))) := by rw [hc]
        _ = _ := by ring

theorem pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn_of_pos
    (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiWholeLineMomentPolynomial s (n+1) hs =
      C (Complex.I^n*Complex.ofReal (s*(2*s+((n+1:ℕ):ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2))))*
          (continuousHahn s hs n).comp (C (-Complex.I)*(X+1)) := by
  rw [←pseudoJacobiRealMomentPolynomial_map,
    pseudoJacobiRealMomentPolynomial_eq_realHahn_of_pos,
    complexification_realHahn_scalar]

theorem normalized_cauchyEigenvalueMoment_eq_continuousHahn_of_pos
    (s : ℝ) (n : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s (n+1) hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)) =
      Complex.I^n*Complex.ofReal (s*(2*s+((n+1:ℕ):ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2)))*
          (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  rw [normalized_cauchyEigenvalueMoment s (n+1) hs (by omega),
    pseudoJacobiWholeLineMomentPolynomial_eq_continuousHahn_of_pos]
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one]

theorem cauchyEigenvalueMoment_eq_continuousHahn_of_pos
    (s : ℝ) (n : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s (n+1) hs k hk hsk =
      Complex.I^n*Complex.ofReal (s*(2*s+((n+1:ℕ):ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  have h := normalized_cauchyEigenvalueMoment_eq_continuousHahn_of_pos s n hs k hk hsk
  have hd : Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2) ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  apply (div_eq_iff hd).mp at h
  rw [h]
  ring

/-- The eigenvalue form of the Hahn moment formula on the full positive-s
parameter domain and full complex convergence strip. -/
theorem cauchyEigenvalueMoment_eq_continuousHahn_all_s
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    cauchyEigenvalueMoment s N hs k hk hsk =
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1)) := by
  cases N with
  | zero => omega
  | succ n =>
    simpa only [Nat.add_sub_cancel] using cauchyEigenvalueMoment_eq_continuousHahn_of_pos s n hs k hk hsk

private theorem regularMomentCoefficient_pos (s : ℝ) (n : ℕ) (hs : 0<s) :
    0<s*(2*s+((n+1:ℕ):ℝ)) /
      (2*Real.sqrt Real.pi*Real.Gamma (s+((n+1:ℕ):ℝ)+1/2)) := by
  apply div_pos
  · positivity
  · exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by positivity))

theorem differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero_of_pos
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    differenceOperator s N (pseudoJacobiRealMomentPolynomial s N hs)=0 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [pseudoJacobiRealMomentPolynomial_eq_realHahn_of_pos,
      differenceOperator_C_mul,differenceOperator_realHahnPolynomial,mul_zero]

theorem natDegree_pseudoJacobiRealMomentPolynomial_of_pos
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiRealMomentPolynomial s N hs).natDegree=N-1 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [pseudoJacobiRealMomentPolynomial_eq_realHahn_of_pos,
      natDegree_C_mul, natDegree_realHahnPolynomial]
    · omega
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (regularMomentCoefficient_pos s n hs).ne'

theorem natDegree_pseudoJacobiWholeLineMomentPolynomial_of_pos
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).natDegree=N-1 := by
  rw [←pseudoJacobiRealMomentPolynomial_map,
    natDegree_map_eq_of_injective Complex.ofReal_injective]
  exact natDegree_pseudoJacobiRealMomentPolynomial_of_pos s N hs hN

theorem pseudoJacobiRealMomentPolynomial_reflection_of_pos
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiRealMomentPolynomial s N hs).comp (-X-2) =
      C ((-1:ℝ)^(N-1))*pseudoJacobiRealMomentPolynomial s N hs := by
  cases N with
  | zero => omega
  | succ n =>
    rw [pseudoJacobiRealMomentPolynomial_eq_realHahn_of_pos, mul_comp, C_comp,
      realHahnPolynomial_reflection]
    simp only [Nat.add_sub_cancel]
    ring

/-- The literal printed equation (37) on the domain where its Gamma quotient
has no poles. The regular-coefficient theorem above covers the excluded
positive half-integer parameters as well. -/
theorem cauchyEigenvalueMoment_eq_printedEq37_off_poles
    (s : ℝ) (n : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2)
    (hnonpole : ∀ m : ℕ, (s:ℂ)+1/2 ≠ (m:ℂ)) :
    cauchyEigenvalueMoment s (n+1) hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)) =
      (Complex.I^(-(n:ℤ))*Complex.Gamma (1/2-(s:ℂ)-((n+1:ℕ):ℂ)) /
        (Complex.Gamma ((s:ℂ)+3/2)*Complex.Gamma (-(s:ℂ)-1/2)) *
          ((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ)))/(2*(Real.sqrt Real.pi:ℂ)))*
            (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  rw [printedEq37_prefactor_eq_regular s hs n hnonpole]
  simpa only [Nat.cast_add,Nat.cast_one] using
    normalized_cauchyEigenvalueMoment_eq_continuousHahn_of_pos s n hs k hk hsk

theorem exists_polynomial_normalized_cauchyEigenvalueMoment_exact_degree
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X], q.natDegree=N-1 ∧ ∀ k : ℂ,
      ∀ (hk : -1/2<k.re) (hsk : k.re<s-1/2),
      cauchyEigenvalueMoment s N hs k hk hsk /
        (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact ⟨pseudoJacobiWholeLineMomentPolynomial s N hs,
    natDegree_pseudoJacobiWholeLineMomentPolynomial_of_pos s N hs hN,
    normalized_cauchyEigenvalueMoment s N hs hN⟩

end CauchyMoments
end
