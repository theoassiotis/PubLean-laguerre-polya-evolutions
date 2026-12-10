/- Gamma-normalized complex moments of the finite pseudo-Jacobi kernel. -/
module
public import CauchyMoments.PseudoJacobiDensity
public import CauchyMoments.WeightedPolynomialMoment

/-!
# Gamma-normalized moments of the finite pseudo-Jacobi kernel

The kernel is an even polynomial in the real variable, so its contraction is
a polynomial of degree at most `N - 1` in the squared variable. Absorbing the
factor `1 + x^2` into the Cauchy weight allows the checked beta moment
transform to give one fixed polynomial on the whole convergence strip.
Even reflection gives the whole-line absolute-power version with its factor
of two. These are kernel moments; ensemble expectations require a separate
identification with the actual eigenvalue law.
-/

public section
noncomputable section
open Polynomial MeasureTheory Set
namespace CauchyMoments

theorem natDegree_pseudoJacobiQuadraticMomentPolynomial_le (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiQuadraticMomentPolynomial s N hs).natDegree≤N := by
  by_cases hN : 0<N
  · exact (natDegree_pseudoJacobiQuadraticMomentPolynomial s N hs hN).le
  · have hN0 : N=0 := by omega
    subst N
    have hk : pseudoJacobiKernelPolynomial s 0 hs=0 := by
      exact Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    simp only [pseudoJacobiQuadraticMomentPolynomial, pseudoJacobiMomentPolynomial,
      hk, mul_zero]
    simp [contract]

@[expose] def pseudoJacobiQuadraticKernelPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ[X] :=
  (pseudoJacobiKernelPolynomial s N hs).contract 2

theorem pseudoJacobiQuadraticKernelPolynomial_comp (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiQuadraticKernelPolynomial s N hs).comp (X^2)=pseudoJacobiKernelPolynomial s N hs := by
  unfold pseudoJacobiQuadraticKernelPolynomial
  rw [←expand_eq_comp_X_pow]
  ext n
  rw [coeff_expand (by omega : 0<2)]
  by_cases hn : 2∣n
  · rw [ite_eq_left hn, coeff_contract (by omega : 2≠0), Nat.div_mul_cancel hn]
  · rw [ite_eq_right hn]
    have hc := congrArg (fun q : ℝ[X] => q.coeff n) (pseudoJacobiKernelPolynomial_parity s N hs)
    have he : ((pseudoJacobiKernelPolynomial s N hs).comp (-X)).coeff n=
        (pseudoJacobiKernelPolynomial s N hs).coeff n*(-1:ℝ)^n := by
      rw [show (-X:ℝ[X])=C (-1:ℝ)*X by simp, comp_C_mul_X_coeff]
    rw [he] at hc
    have hodd : Odd n := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using hn)
    rw [hodd.neg_one_pow] at hc
    linarith

theorem natDegree_pseudoJacobiQuadraticKernelPolynomial_le (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiQuadraticKernelPolynomial s N hs).natDegree≤N-1 := by
  have hd := congrArg Polynomial.natDegree (pseudoJacobiQuadraticKernelPolynomial_comp s N hs)
  rw [←expand_eq_comp_X_pow, natDegree_expand] at hd
  have hk := natDegree_pseudoJacobiKernelPolynomial_le s N hs
  omega

@[expose] def pseudoJacobiHalfLineMomentPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℂ[X] :=
  betaMomentPolynomial (s:ℂ) (by simpa using hs) (N-1)
    ((pseudoJacobiQuadraticKernelPolynomial s N hs).map Complex.ofRealHom)

theorem natDegree_pseudoJacobiHalfLineMomentPolynomial_le (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiHalfLineMomentPolynomial s N hs).natDegree≤N-1 :=
  natDegree_betaMomentPolynomial_le _ _ _ _

private theorem kernel_reduced_moment_pointwise (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (x : ℝ) :
    ((pseudoJacobiQuadraticKernelPolynomial s N hs).map Complex.ofRealHom).eval ((x:ℂ)^2) *
        (1+(x:ℂ)^2)^(-((s:ℂ)+((N-1:ℕ):ℂ))) =
      (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ) := by
  have he := congrArg (fun p : ℝ[X] => p.eval x) (pseudoJacobiQuadraticKernelPolynomial_comp s N hs)
  simp only [eval_comp, eval_pow, eval_X] at he
  have hp : ((pseudoJacobiQuadraticKernelPolynomial s N hs).map Complex.ofRealHom).eval
      ((x:ℂ)^2) = (((pseudoJacobiQuadraticKernelPolynomial s N hs).eval (x^2):ℝ):ℂ) := by
    rw [←Complex.ofReal_pow]
    exact eval_map_apply Complex.ofRealHom (x^2)
  rw [hp, he]
  have hw : (1+(x:ℂ)^2)^(-((s:ℂ)+(N:ℂ))) = (cauchyWeight (s+(N:ℝ)) x:ℂ) := by
    unfold cauchyWeight
    rw [Complex.ofReal_cpow (by positivity : (0:ℝ)≤1+x^2)]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_natCast]
  have heq : -((s:ℂ)+((N-1:ℕ):ℂ))=1+(-((s:ℂ)+(N:ℂ))) := by
    rw [Nat.cast_sub (by omega : 1≤N), Nat.cast_one]
    ring
  rw [heq, Complex.cpow_add _ _ (by
    have h : (0:ℝ)<1+x^2 := by positivity
    exact_mod_cast h.ne'), Complex.cpow_one, hw]
  simp only [pseudoJacobiKernelDensity, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_pow]
  ring

private theorem kernel_moment_pointwise (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) :
    ((pseudoJacobiQuadraticMomentPolynomial s N hs).map Complex.ofRealHom).eval ((x:ℂ)^2) *
        (1+(x:ℂ)^2)^(-((s:ℂ)+(N:ℂ))) =
      (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ) := by
  have he := congrArg (fun p : ℝ[X] => p.eval x)
    (pseudoJacobiQuadraticMomentPolynomial_comp s N hs)
  simp only [eval_comp, eval_pow, eval_X, pseudoJacobiMomentPolynomial,
    eval_mul, eval_add, eval_one] at he
  have hp : ((pseudoJacobiQuadraticMomentPolynomial s N hs).map Complex.ofRealHom).eval
      ((x:ℂ)^2) = (((pseudoJacobiQuadraticMomentPolynomial s N hs).eval (x^2):ℝ):ℂ) := by
    rw [←Complex.ofReal_pow]
    exact eval_map_apply Complex.ofRealHom (x^2)
  rw [hp, he]
  have hw : (1+(x:ℂ)^2)^(-((s:ℂ)+(N:ℂ))) = (cauchyWeight (s+(N:ℝ)) x:ℂ) := by
    unfold cauchyWeight
    rw [Complex.ofReal_cpow (by positivity : (0:ℝ)≤1+x^2)]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [hw]
  simp only [pseudoJacobiKernelDensity, Complex.ofReal_mul]
  ring

theorem integrableOn_pseudoJacobiKernelMoment (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*k)*
      (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ)) (Ioi 0) := by
  have hp : ((pseudoJacobiQuadraticMomentPolynomial s N hs).map Complex.ofRealHom).natDegree≤N :=
    natDegree_map_le.trans (natDegree_pseudoJacobiQuadraticMomentPolynomial_le s N hs)
  have hi := integrableOn_weightedPolynomialMoment (s:ℂ) (by simpa using hs) N _ hp k hk
    (by simpa using hsk)
  exact hi.congr_fun (fun x _ => by dsimp only; rw [mul_assoc, kernel_moment_pointwise]) measurableSet_Ioi

theorem normalized_halfLine_pseudoJacobiKernelMoment (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k)*
      (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ)) /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)) =
      (pseudoJacobiHalfLineMomentPolynomial s N hs).eval k := by
  have hp : ((pseudoJacobiQuadraticKernelPolynomial s N hs).map Complex.ofRealHom).natDegree≤N-1 :=
    natDegree_map_le.trans (natDegree_pseudoJacobiQuadraticKernelPolynomial_le s N hs)
  have h := normalized_weightedPolynomialMoment (s:ℂ) (by simpa using hs) (N-1) _ hp k hk
    (by simpa using hsk)
  change _ = (betaMomentPolynomial (s:ℂ) _ (N-1) _).eval k
  rw [←h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [mul_assoc, kernel_reduced_moment_pointwise s N hs hN]

theorem exists_polynomial_normalized_halfLine_pseudoJacobiKernelMoment
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X], q.natDegree≤N-1 ∧ ∀ k : ℂ, -1/2<k.re → k.re<s-1/2 →
      (∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k)*
        (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ)) /
        (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact ⟨pseudoJacobiHalfLineMomentPolynomial s N hs,
    natDegree_pseudoJacobiHalfLineMomentPolynomial_le s N hs,
    normalized_halfLine_pseudoJacobiKernelMoment s N hs hN⟩


theorem pseudoJacobiKernelDensity_neg (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) :
    pseudoJacobiKernelDensity s N hs (-x)=pseudoJacobiKernelDensity s N hs x := by
  have hp := congrArg (fun p : ℝ[X] => p.eval x) (pseudoJacobiKernelPolynomial_parity s N hs)
  simp only [eval_comp, eval_neg, eval_X] at hp
  unfold pseudoJacobiKernelDensity
  rw [hp, cauchyWeight_neg]

@[expose] def pseudoJacobiKernelMomentIntegrand (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (x : ℝ) : ℂ :=
  ((|x|:ℝ):ℂ)^(2*k)*(((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ)

theorem pseudoJacobiKernelMomentIntegrand_neg (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (x : ℝ) :
    pseudoJacobiKernelMomentIntegrand s N hs k (-x)=pseudoJacobiKernelMomentIntegrand s N hs k x := by
  simp only [pseudoJacobiKernelMomentIntegrand, abs_neg, neg_sq, pseudoJacobiKernelDensity_neg]

private theorem integrableOn_kernelMoment_Ioi (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    IntegrableOn (pseudoJacobiKernelMomentIntegrand s N hs k) (Ioi 0) := by
  exact (integrableOn_pseudoJacobiKernelMoment s N hs k hk hsk).congr_fun
    (fun x hx => by simp only [pseudoJacobiKernelMomentIntegrand, abs_of_pos hx]) measurableSet_Ioi

private theorem integrableOn_kernelMoment_Iic (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    IntegrableOn (pseudoJacobiKernelMomentIntegrand s N hs k) (Iic 0) := by
  rw [←Measure.map_neg_eq_self (volume : Measure ℝ)]
  let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  rw [e.integrableOn_map_iff]
  simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  exact (integrableOn_kernelMoment_Ioi s N hs k hk hsk).congr_fun
    (fun x _ => (pseudoJacobiKernelMomentIntegrand_neg s N hs k x).symm) measurableSet_Ioi

theorem integrable_pseudoJacobiKernelMoment (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (pseudoJacobiKernelMomentIntegrand s N hs k) := by
  have hi := (integrableOn_kernelMoment_Iic s N hs k hk hsk).union
    (integrableOn_kernelMoment_Ioi s N hs k hk hsk)
  simpa only [Iic_union_Ioi, integrableOn_univ] using hi

theorem integral_pseudoJacobiKernelMoment_eq_twice (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ x : ℝ, pseudoJacobiKernelMomentIntegrand s N hs k x)=
      2*(∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k)*
        (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ)) := by
  rw [←intervalIntegral.integral_Iic_add_Ioi (integrableOn_kernelMoment_Iic s N hs k hk hsk)
    (integrableOn_kernelMoment_Ioi s N hs k hk hsk)]
  have hleft : (∫ x : ℝ in Iic 0, pseudoJacobiKernelMomentIntegrand s N hs k x)=
      ∫ x : ℝ in Ioi 0, pseudoJacobiKernelMomentIntegrand s N hs k x := by
    rw [←neg_zero, ←integral_comp_neg_Ioi, neg_zero]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    exact pseudoJacobiKernelMomentIntegrand_neg s N hs k x
  rw [hleft]
  have hright : (∫ x : ℝ in Ioi 0, pseudoJacobiKernelMomentIntegrand s N hs k x)=
      ∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k)*
        (((1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [pseudoJacobiKernelMomentIntegrand, abs_of_pos hx]
  rw [hright]
  ring

@[expose] def pseudoJacobiWholeLineMomentPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℂ[X] :=
  C 2*pseudoJacobiHalfLineMomentPolynomial s N hs

theorem natDegree_pseudoJacobiWholeLineMomentPolynomial_le (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).natDegree≤N-1 :=
  (natDegree_C_mul_le _ _).trans (natDegree_pseudoJacobiHalfLineMomentPolynomial_le s N hs)

theorem normalized_pseudoJacobiKernelMoment (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) (k : ℂ)
    (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ x : ℝ, pseudoJacobiKernelMomentIntegrand s N hs k x) /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)) =
      (pseudoJacobiWholeLineMomentPolynomial s N hs).eval k := by
  rw [integral_pseudoJacobiKernelMoment_eq_twice s N hs k hk hsk, mul_div_assoc,
    normalized_halfLine_pseudoJacobiKernelMoment s N hs hN k hk hsk]
  rw [pseudoJacobiWholeLineMomentPolynomial, eval_mul, eval_C]

theorem exists_polynomial_normalized_pseudoJacobiKernelMoment
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X], q.natDegree≤N-1 ∧ ∀ k : ℂ, -1/2<k.re → k.re<s-1/2 →
      (∫ x : ℝ, pseudoJacobiKernelMomentIntegrand s N hs k x) /
        (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  exact ⟨pseudoJacobiWholeLineMomentPolynomial s N hs,
    natDegree_pseudoJacobiWholeLineMomentPolynomial_le s N hs,
    normalized_pseudoJacobiKernelMoment s N hs hN⟩

end CauchyMoments
end
