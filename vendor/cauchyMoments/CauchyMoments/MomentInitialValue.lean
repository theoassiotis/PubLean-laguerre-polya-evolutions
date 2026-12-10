/- Initial value of the Cauchy finite-kernel moment. -/
module
public import CauchyMoments.PseudoJacobiMoment
public import CauchyMoments.PseudoJacobiRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The zeroth initial moment

Stein's identity applied to `X p_n^2`, together with the proved lowering
identity and monic orthogonality, evaluates each diagonal second moment.
A finite rational telescoping sum gives the initial value from source
Proposition 3.2, on the full convergence range `s > 1/2`.

The same evaluation fixes the value at zero and proves nonvanishing of the
Gamma-normalized kernel moment polynomial. These declarations concern the
literal finite kernel; transfer to an ensemble expectation uses the separate
proved eigenvalue-intensity identification.
-/

public section
noncomputable section
open Polynomial MeasureTheory Set
namespace CauchyMoments

private theorem integral_X_pseudoJacobi_adjacent (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A-1/2) (hn1 : 1≤n) :
    cauchyPolynomialIntegral A (X*pseudoJacobiPolynomial A n (by linarith)*
      pseudoJacobiPolynomial A (n-1) (by
        have h : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
        linarith)) = pseudoJacobiNorm A n hn := by
  have hp : (n:ℝ)<A := by linarith
  have hprev : ((n-1:ℕ):ℝ)<A := by
    have h : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
    linarith
  let p := pseudoJacobiPolynomial A n hp
  let r := pseudoJacobiPolynomial A (n-1) hprev
  have hr : r.Monic := monic_pseudoJacobiPolynomial _ _ _
  have hm : (X*r).Monic := monic_X.mul hr
  have hdp : p.natDegree=n := natDegree_pseudoJacobiPolynomial _ _ _
  have hdx : (X*r).natDegree=n := by
    rw [natDegree_X_mul hr.ne_zero, show r.natDegree=n-1 from natDegree_pseudoJacobiPolynomial _ _ _]
    omega
  have hdeg : (X*r-p).degree<(n:WithBot ℕ) := by
    have hd : (X*r).degree=p.degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (monic_pseudoJacobiPolynomial A n hp).ne_zero, hdx, hdp]
    have hh := degree_sub_lt_left hd hm.ne_zero
      (by rw [hm.leadingCoeff, (monic_pseudoJacobiPolynomial A n hp).leadingCoeff])
    simpa only [degree_eq_natDegree hm.ne_zero, hdx] using hh
  have he := cauchyPolynomialIntegral_pseudoJacobi_mul_lower A n hn (X*r-p) hdeg
  have hi1 : Integrable (fun x : ℝ => (X*p*r).eval x*cauchyWeight A x) := by
    apply integrable_cauchyPolynomial
    have hd : (X*p*r).natDegree≤2*n := by
      have h1 := natDegree_mul_le (p:=p) (q:=X*r)
      rw [hdp,hdx] at h1
      have heq : X*p*r=p*(X*r) := by ring
      rw [heq]
      omega
    have hc : ((X*p*r).natDegree:ℝ)≤2*(n:ℝ) := by exact_mod_cast hd
    linarith
  have hi2 := integrable_pseudoJacobiSquare A n hp hn
  have hpoly : p*(X*r-p)=X*p*r-p*p := by ring
  change cauchyPolynomialIntegral A (p*(X*r-p))=0 at he
  rw [hpoly, cauchyPolynomialIntegral_sub A _ _ hi1 hi2] at he
  change _ = cauchyPolynomialIntegral A (p*p)
  linarith

private theorem integral_pseudoJacobi_diagonal_second (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A-3/2) :
    cauchyPolynomialIntegral A (X^2*(pseudoJacobiPolynomial A n (by linarith))^2) =
      ((1+2*((n:ℝ)*(2*A-n)/(2*A-2*n+1)))/(2*A-2*n-3))*
        pseudoJacobiNorm A n (by linarith) := by
  have hp : (n:ℝ)<A := by linarith
  have hL2 : (n:ℝ)<A-1/2 := by linarith
  let p := pseudoJacobiPolynomial A n hp
  have hdp : p.natDegree=n := natDegree_pseudoJacobiPolynomial _ _ _
  have hi (q : ℝ[X]) (hq : q.natDegree≤2*n+2) :
      Integrable (fun x : ℝ => q.eval x*cauchyWeight A x) := by
    apply integrable_cauchyPolynomial
    have hc : (q.natDegree:ℝ)≤2*(n:ℝ)+2 := by exact_mod_cast hq
    linarith
  have hd2 : (p^2).natDegree≤2*n+2 := by rw [natDegree_pow,hdp]; omega
  have hdx2 : (X^2*p^2).natDegree≤2*n+2 := by
    have hh := natDegree_mul_le (p:=(X:ℝ[X])^2) (q:=p^2)
    rw [natDegree_X_pow, natDegree_pow,hdp] at hh
    omega
  have hdX : (X*p^2).natDegree≤2*n+1 := by
    have hh := natDegree_mul_le (p:=(X:ℝ[X])) (q:=p^2)
    rw [natDegree_X, natDegree_pow,hdp] at hh
    omega
  have he := cauchyPolynomialIntegral_stein A (X*p^2) (by
    have hc : ((X*p^2).natDegree:ℝ)≤2*(n:ℝ)+1 := by exact_mod_cast hdX
    linarith)
  have hden : 2*A-2*(n:ℝ)-3≠0 := by linarith
  by_cases hn1 : 1≤n
  · have hprev : ((n-1:ℕ):ℝ)<A := by
      have h : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
      linarith
    let r := pseudoJacobiPolynomial A (n-1) hprev
    let c : ℝ := (n:ℝ)*(2*A-n)/(2*A-2*n+1)
    have hl : (1+X^2)*p.derivative=C (n:ℝ)*X*p+C c*r := by
      have h := pseudoJacobiPolynomial_lower A n hp (by linarith) hn1
      change (1+X^2)*p.derivative+C (-(n:ℝ))*X*p=C c*r at h
      rw [map_neg] at h
      linear_combination h
    have hid : (X*p*r).natDegree≤2*n+2 := by
      have hh := natDegree_mul_le (p:=X*p) (q:=r)
      have hh1 := natDegree_mul_le (p:=(X:ℝ[X])) (q:=p)
      rw [natDegree_X,hdp] at hh1
      rw [show r.natDegree=n-1 from natDegree_pseudoJacobiPolynomial _ _ _] at hh
      omega
    have hpoly : (1+X^2)*(X*p^2).derivative-2*C (A-1)*X*(X*p^2) =
        p^2+C (2*(n:ℝ)+3-2*A)*(X^2*p^2)+C (2*c)*(X*p*r) := by
      simp only [derivative_mul, derivative_X, derivative_pow, Nat.cast_two, one_mul,
        map_mul, map_add, map_sub, map_ofNat, map_one]
      linear_combination 2*X*p*hl
    rw [hpoly, cauchyPolynomialIntegral_add A _ _
      (hi _ (by apply natDegree_add_le_of_degree_le hd2; exact (natDegree_C_mul_le _ _).trans hdx2))
      (hi _ ((natDegree_C_mul_le _ _).trans hid)),
      cauchyPolynomialIntegral_add A _ _ (hi _ hd2)
        (hi _ ((natDegree_C_mul_le _ _).trans hdx2)),
      cauchyPolynomialIntegral_C_mul, cauchyPolynomialIntegral_C_mul] at he
    have hcross : cauchyPolynomialIntegral A (X*p*r)=pseudoJacobiNorm A n hL2 :=
      integral_X_pseudoJacobi_adjacent A n hL2 hn1
    have hnorm : cauchyPolynomialIntegral A (p^2)=pseudoJacobiNorm A n hL2 := by
      rw [pow_two]; rfl
    rw [hcross, hnorm] at he
    change cauchyPolynomialIntegral A (X^2*p^2) = ((1+2*c)/(2*A-2*n-3))*_
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden).mpr
    linear_combination -he
  · have hn0 : n=0 := by omega
    have hp0 : p=1 := by
      dsimp [p]
      simp only [hn0]
      simp [pseudoJacobiPolynomial]
    change cauchyPolynomialIntegral A (X^2*p^2)=_*pseudoJacobiNorm A n hL2
    have hnorm : pseudoJacobiNorm A n hL2=cauchyPolynomialIntegral A 1 := by
      unfold pseudoJacobiNorm
      change cauchyPolynomialIntegral A (p*p)=_
      rw [hp0, mul_one]
    rw [hp0] at he ⊢
    rw [hnorm]
    simp only [hn0, one_pow, mul_one, derivative_X, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, sub_zero] at he ⊢
    have hpoly : (1+X^2)-2*C (A-1)*X*X=1+C (3-2*A)*X^2 := by
      simp only [map_sub, map_mul, map_ofNat, map_one]
      ring
    rw [hpoly, cauchyPolynomialIntegral_add A _ _ (hi _ (by simp))
      (hi _ ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega))), cauchyPolynomialIntegral_C_mul] at he
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by have h := hn; rw [hn0] at h; norm_num at h; linarith : 2*A-3≠0)).mpr
    linear_combination -he


private theorem diagonal_initial_sum (A : ℝ) (N : ℕ) (hN : (N:ℝ)<A-1/2) :
    (∑ j ∈ Finset.range N, (1+(1+2*((j:ℝ)*(2*A-(j:ℝ))/(2*A-2*(j:ℝ)+1)))/(2*A-2*(j:ℝ)-3))) =
      (2*A-2*N)*(N:ℝ)*(2*A-N)/((2*A-2*N-1)*(2*A-2*N+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (by push_cast at hN; linarith)]
    push_cast
    have hN' : (N:ℝ)+1<A-1/2 := by exact_mod_cast hN
    have h0' : 2*(A-(N:ℝ))-3≠0 := by linarith
    have h1' : 2*(A-(N:ℝ))-1≠0 := by linarith
    have h2' : 2*(A-(N:ℝ))+1≠0 := by linarith
    have h3' : 2*(A-((N:ℝ)+1))-1≠0 := by linarith
    have h4' : 2*(A-((N:ℝ)+1))+1≠0 := by linarith
    field_simp [h0',h1',h2',h3',h4']
    ring


theorem cauchyPolynomialIntegral_pseudoJacobiMomentPolynomial_zero (s : ℝ) (N : ℕ)
    (hs : 0<s) (hhalf : 1/2<s) :
    cauchyPolynomialIntegral (s+(N:ℝ)) (pseudoJacobiMomentPolynomial s N hs)=
      2*s*(N:ℝ)*(2*s+N)/((2*s-1)*(2*s+1)) := by
  let A := s+(N:ℝ)
  have hsmall (j : Fin N) : (j.val:ℝ)<A-3/2 := by
    have hj : (j.val:ℝ)+1≤(N:ℝ) := by exact_mod_cast j.isLt
    dsimp [A]
    linarith
  have hd (j : Fin N) : ((1+X^2)*(pseudoJacobiFinitePolynomial s N hs j)^2).natDegree≤
      2*j.val+2 := by
    have hi := natDegree_mul_le (p:=(1+X^2:ℝ[X])) (q:=(pseudoJacobiFinitePolynomial s N hs j)^2)
    have h1 : (1+X^2:ℝ[X]).natDegree≤2 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    rw [natDegree_pow, natDegree_pseudoJacobiFinitePolynomial] at hi
    omega
  have hi (j : Fin N) : Integrable (fun x : ℝ =>
      ((1+X^2)*(pseudoJacobiFinitePolynomial s N hs j)^2).eval x*cauchyWeight A x) := by
    apply integrable_cauchyPolynomial
    have hc : (((1+X^2)*(pseudoJacobiFinitePolynomial s N hs j)^2).natDegree:ℝ)≤2*(j.val:ℝ)+2 := by
      exact_mod_cast hd j
    have hj := hsmall j
    linarith
  have hiv (j : Fin N) : Integrable (fun x : ℝ =>
      (C ((pseudoJacobiFiniteNorm s N hs j)⁻¹)*
        ((1+X^2)*(pseudoJacobiFinitePolynomial s N hs j)^2)).eval x*cauchyWeight A x) := by
    simpa only [eval_mul,eval_C,mul_assoc] using (hi j).const_mul ((pseudoJacobiFiniteNorm s N hs j)⁻¹)
  have hval (j : Fin N) : cauchyPolynomialIntegral A
      (C ((pseudoJacobiFiniteNorm s N hs j)⁻¹)*
        ((1+X^2)*(pseudoJacobiFinitePolynomial s N hs j)^2)) =
      1+(1+2*((j.val:ℝ)*(2*A-j.val)/(2*A-2*j.val+1)))/(2*A-2*j.val-3) := by
    let p := pseudoJacobiFinitePolynomial s N hs j
    have hp : (1+X^2)*p^2=p^2+X^2*p^2 := by ring
    have hi0 : Integrable (fun x : ℝ => (p^2).eval x*cauchyWeight A x) := by
      simpa only [p,pseudoJacobiFinitePolynomial,pow_two,A] using integrable_pseudoJacobiSquare A j.val
        (pseudoJacobiFinite_admissible s N hs j) (pseudoJacobiFinite_L2 s N hs j)
    have hi2 : Integrable (fun x : ℝ => (X^2*p^2).eval x*cauchyWeight A x) := by
      apply integrable_cauchyPolynomial
      have hdeg : (X^2*p^2).natDegree≤2*j.val+2 := by
        have hh := natDegree_mul_le (p:=(X:ℝ[X])^2) (q:=p^2)
        rw [natDegree_X_pow,natDegree_pow,
          show p.natDegree=j.val from natDegree_pseudoJacobiFinitePolynomial s N hs j] at hh
        omega
      have hc : ((X^2*p^2).natDegree:ℝ)≤2*(j.val:ℝ)+2 := by exact_mod_cast hdeg
      have hj := hsmall j
      linarith
    have hnorm : cauchyPolynomialIntegral A (p^2)=pseudoJacobiFiniteNorm s N hs j := by
      rw [pow_two]
      rfl
    have hm : cauchyPolynomialIntegral A (X^2*p^2)=
        ((1+2*((j.val:ℝ)*(2*A-j.val)/(2*A-2*j.val+1)))/(2*A-2*j.val-3))*
          pseudoJacobiFiniteNorm s N hs j := integral_pseudoJacobi_diagonal_second A j.val (hsmall j)
    change cauchyPolynomialIntegral A (C _*((1+X^2)*p^2))=_
    rw [cauchyPolynomialIntegral_C_mul,hp,cauchyPolynomialIntegral_add A _ _ hi0 hi2,hnorm,hm]
    have hh := (pseudoJacobiFiniteNorm_pos s N hs j).ne'
    calc
      _ = ((pseudoJacobiFiniteNorm s N hs j)⁻¹*pseudoJacobiFiniteNorm s N hs j)*
          (1+(1+2*((j.val:ℝ)*(2*A-j.val)/(2*A-2*j.val+1)))/(2*A-2*j.val-3)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hh,one_mul]
  have hpoly : pseudoJacobiMomentPolynomial s N hs =
      ∑ j : Fin N, C ((pseudoJacobiFiniteNorm s N hs j)⁻¹)*
        ((1+X^2)*(pseudoJacobiFinitePolynomial s N hs j)^2) := by
    unfold pseudoJacobiMomentPolynomial pseudoJacobiKernelPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hpoly]
  unfold cauchyPolynomialIntegral
  simp_rw [eval_finsetSum,Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun j _ => hiv j)]
  change (∑ j : Fin N, cauchyPolynomialIntegral A _)=_
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    1+(1+2*((j:ℝ)*(2*A-j)/(2*A-2*j+1)))/(2*A-2*j-3))]
  have hh := diagonal_initial_sum A N (by dsimp [A]; linarith)
  rw [hh]
  dsimp [A]
  ring

theorem integral_one_add_sq_pseudoJacobiKernelDensity (s : ℝ) (N : ℕ)
    (hs : 0<s) (hhalf : 1/2<s) :
    (∫ x : ℝ, (1+x^2)*pseudoJacobiKernelDensity s N hs x)=
      2*s*(N:ℝ)*(2*s+N)/((2*s-1)*(2*s+1)) := by
  have h := cauchyPolynomialIntegral_pseudoJacobiMomentPolynomial_zero s N hs hhalf
  unfold cauchyPolynomialIntegral pseudoJacobiMomentPolynomial at h
  simpa only [eval_mul,eval_add,eval_one,eval_pow,eval_X,pseudoJacobiKernelDensity,mul_assoc] using h


theorem pseudoJacobiWholeLineMomentPolynomial_eval_zero (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) (hhalf : 1/2<s) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).eval 0 =
      ((2*s*(N:ℝ)*(2*s+N)/((2*s-1)*(2*s+1)):ℝ):ℂ) /
        (Complex.Gamma (1/2)*Complex.Gamma ((s:ℂ)-1/2)) := by
  have hh := normalized_pseudoJacobiKernelMoment s N hs hN 0 (by norm_num) (by norm_num; linarith)
  have hi : (∫ x : ℝ, pseudoJacobiKernelMomentIntegrand s N hs 0 x)=
      ((∫ x : ℝ, (1+x^2)*pseudoJacobiKernelDensity s N hs x:ℝ):ℂ) := by
    simp only [pseudoJacobiKernelMomentIntegrand,mul_zero,Complex.cpow_zero,one_mul]
    exact integral_complex_ofReal
  rw [hi, integral_one_add_sq_pseudoJacobiKernelDensity s N hs hhalf] at hh
  simpa only [zero_add,sub_zero] using hh.symm

theorem pseudoJacobiWholeLineMomentPolynomial_eval_zero_ne_zero (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) (hhalf : 1/2<s) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).eval 0≠0 := by
  rw [pseudoJacobiWholeLineMomentPolynomial_eval_zero s N hs hN hhalf]
  have hNreal : (0:ℝ)<N := by exact_mod_cast hN
  have hqpos : 0<2*s*(N:ℝ)*(2*s+N)/((2*s-1)*(2*s+1)) := by
    apply div_pos
    · positivity
    · exact mul_pos (by linarith) (by linarith)
  apply div_ne_zero (Complex.ofReal_ne_zero.mpr hqpos.ne')
  apply mul_ne_zero
  · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)

theorem pseudoJacobiWholeLineMomentPolynomial_ne_zero (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) (hhalf : 1/2<s) :
    pseudoJacobiWholeLineMomentPolynomial s N hs≠0 := by
  intro h
  have he := pseudoJacobiWholeLineMomentPolynomial_eval_zero_ne_zero s N hs hN hhalf
  rw [h,eval_zero] at he
  exact he rfl

end CauchyMoments
end
