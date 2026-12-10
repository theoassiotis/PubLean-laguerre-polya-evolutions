module
public import CauchyMoments.PseudoJacobiDensity
public import CauchyMoments.PositiveRational
public import CauchyMoments.RationalPolynomialFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Rational coefficients of the scaled finite Cauchy kernel

For each positive size `N`, the actual squared norms satisfy
`h_j = beta_j * h_(j-1)` throughout the finite window `j < N` for every
strictly positive parameter `s`. Thus the quotient `h_0 / h_j` is rational
in `s`, with no pole on that domain. Multiplying the literal finite kernel
by `h_0` gives a finite sum with these rational quotients as coefficients.
The polynomial factors are the actual monic pseudo-Jacobi polynomials.

The public parameter families use `PositiveParameter`, so no value outside
the admissible domain is assigned. The reference norm is the actual Cauchy
squared integral; no rationality of that Gamma-valued norm is asserted.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def pseudoJacobiKernelReferenceNorm (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) : ℝ :=
  pseudoJacobiNorm (s+(N:ℝ)) 0 (by
    have hNc : (1:ℝ)≤N := by exact_mod_cast hN
    norm_num
    linarith)

theorem pseudoJacobiKernelReferenceNorm_pos (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    0<pseudoJacobiKernelReferenceNorm s N hs hN :=
  pseudoJacobiNorm_pos _ _ _

theorem pseudoJacobiKernelReferenceNorm_ne_zero (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    pseudoJacobiKernelReferenceNorm s N hs hN≠0 :=
  (pseudoJacobiKernelReferenceNorm_pos s N hs hN).ne'

theorem pseudoJacobiBeta_finite_pos (s : ℝ) (N j : ℕ) (hs : 0<s)
    (hj : j<N) (hjpos : 0<j) : 0<pseudoJacobiBeta (s+(N:ℝ)) j := by
  have hjc : (j:ℝ)+1≤N := by exact_mod_cast hj
  have hj0 : (0:ℝ)<j := by exact_mod_cast hjpos
  unfold pseudoJacobiBeta
  exact div_pos (mul_pos hj0 (by linarith)) (mul_pos (by linarith) (by linarith))

theorem pseudoJacobiFiniteNorm_succ (s : ℝ) (N j : ℕ) (hs : 0<s) (hj : j+1<N) :
    pseudoJacobiFiniteNorm s N hs ⟨j+1,hj⟩ =
      pseudoJacobiBeta (s+(N:ℝ)) (j+1)*pseudoJacobiFiniteNorm s N hs ⟨j,by omega⟩ := by
  have hprev : (((j+1)-1:ℕ):ℝ)<s+(N:ℝ)-1/2 := by
    simpa only [Nat.add_sub_cancel] using pseudoJacobiFinite_L2 s N hs ⟨j,by omega⟩
  have hn : ((j+1:ℕ):ℝ)+1<s+(N:ℝ) := by
    have hc : (j:ℝ)+2≤N := by exact_mod_cast hj
    push_cast
    linarith
  have hrec := pseudoJacobiNorm_recurrence (s+(N:ℝ)) (j+1)
    (pseudoJacobiFinite_L2 s N hs ⟨j+1,hj⟩) hprev hn (by omega)
  simpa only [pseudoJacobiFiniteNorm, Nat.add_sub_cancel] using hrec

@[expose] def pseudoJacobiNormRatio (N : ℕ) (hN : 0<N) (j : Fin N)
    (s : PositiveParameter) : ℝ :=
  pseudoJacobiKernelReferenceNorm s.val N s.property hN /
    pseudoJacobiFiniteNorm s.val N s.property j

@[expose] def pseudoJacobiScaledKernelPolynomial (N : ℕ) (hN : 0<N)
    (s : PositiveParameter) : ℝ[X] :=
  C (pseudoJacobiKernelReferenceNorm s.val N s.property hN)*
    pseudoJacobiKernelPolynomial s.val N s.property

theorem pseudoJacobiNormRatio_pos (N : ℕ) (hN : 0<N) (j : Fin N)
    (s : PositiveParameter) : 0<pseudoJacobiNormRatio N hN j s :=
  div_pos (pseudoJacobiKernelReferenceNorm_pos s.val N s.property hN)
    (pseudoJacobiFiniteNorm_pos s.val N s.property j)

theorem pseudoJacobiNormRatio_zero (N : ℕ) (hN : 0<N) (s : PositiveParameter) :
    pseudoJacobiNormRatio N hN ⟨0,hN⟩ s=1 := by
  unfold pseudoJacobiNormRatio pseudoJacobiFiniteNorm pseudoJacobiKernelReferenceNorm
  exact div_self (pseudoJacobiNorm_ne_zero _ _ _)

theorem pseudoJacobiNormRatio_succ (N : ℕ) (hN : 0<N) (j : ℕ) (hj : j+1<N)
    (s : PositiveParameter) :
    pseudoJacobiNormRatio N hN ⟨j+1,hj⟩ s =
      pseudoJacobiNormRatio N hN ⟨j,by omega⟩ s /
        pseudoJacobiBeta (s.val+(N:ℝ)) (j+1) := by
  unfold pseudoJacobiNormRatio
  rw [pseudoJacobiFiniteNorm_succ, div_div]
  congr 1
  ring

theorem rationalOnPositive_pseudoJacobiBeta (N j : ℕ) (hj : j<N) :
    RationalOnPositive (fun s : PositiveParameter => pseudoJacobiBeta (s.val+(N:ℝ)) j) := by
  let a : PositiveParameter→ℝ := fun s => s.val+(N:ℝ)
  have ha : RationalOnPositive a :=
    RationalOnPositive.parameter.add (RationalOnPositive.const (N:ℝ))
  have htwo : RationalOnPositive (fun s => 2*a s) := (RationalOnPositive.const 2).mul ha
  have hjr : RationalOnPositive (fun _ : PositiveParameter => (j:ℝ)) := RationalOnPositive.const _
  have h2j : RationalOnPositive (fun _ : PositiveParameter => 2*(j:ℝ)) := RationalOnPositive.const _
  have hd1 : RationalOnPositive (fun s => 2*a s-2*j-1) :=
    (htwo.sub h2j).sub (RationalOnPositive.const 1)
  have hd2 : RationalOnPositive (fun s => 2*a s-2*j+1) :=
    (htwo.sub h2j).add (RationalOnPositive.const 1)
  have hne (s : PositiveParameter) : (2*a s-2*j-1)*(2*a s-2*j+1)≠0 := by
    have hjc : (j:ℝ)+1≤N := by exact_mod_cast hj
    have hs := s.property
    dsimp [a]
    exact mul_ne_zero (by linarith) (by linarith)
  exact (hjr.mul (htwo.sub hjr)).div (hd1.mul hd2) hne

theorem rationalOnPositive_pseudoJacobiNormRatio (N : ℕ) (hN : 0<N) (j : Fin N) :
    RationalOnPositive (pseudoJacobiNormRatio N hN j) := by
  have haux : ∀ j (hj : j<N),
      RationalOnPositive (fun s => pseudoJacobiNormRatio N hN ⟨j,hj⟩ s) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have heq : (fun s : PositiveParameter => pseudoJacobiNormRatio N hN ⟨0,hj⟩ s) =
          (fun _ => (1:ℝ)) := by
        funext s
        exact pseudoJacobiNormRatio_zero N hN s
      rw [heq]
      exact RationalOnPositive.const 1
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hb := rationalOnPositive_pseudoJacobiBeta N (j+1) hj
      have hne (s : PositiveParameter) : pseudoJacobiBeta (s.val+(N:ℝ)) (j+1)≠0 :=
        (pseudoJacobiBeta_finite_pos s.val N (j+1) s.property hj (by omega)).ne'
      have heq : (fun s : PositiveParameter => pseudoJacobiNormRatio N hN ⟨j+1,hj⟩ s) =
          (fun s => pseudoJacobiNormRatio N hN ⟨j,by omega⟩ s /
            pseudoJacobiBeta (s.val+(N:ℝ)) (j+1)) := by
        funext s
        exact pseudoJacobiNormRatio_succ N hN j hj s
      rw [heq]
      exact hprev.div hb hne
  exact haux j.val j.isLt

theorem pseudoJacobiScaledKernelPolynomial_eq_sum (N : ℕ) (hN : 0<N)
    (s : PositiveParameter) :
    pseudoJacobiScaledKernelPolynomial N hN s =
      ∑ j : Fin N, C (pseudoJacobiNormRatio N hN j s)*
        (pseudoJacobiFinitePolynomial s.val N s.property j)^2 := by
  unfold pseudoJacobiScaledKernelPolynomial pseudoJacobiKernelPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc, ←map_mul]
  rfl

theorem rationalPolynomialOnPositive_pseudoJacobiScaledKernelPolynomial (N : ℕ) (hN : 0<N) :
    RationalPolynomialOnPositive (pseudoJacobiScaledKernelPolynomial N hN) := by
  have hterm (j : Fin N) : RationalPolynomialOnPositive (fun s : PositiveParameter =>
      C (pseudoJacobiNormRatio N hN j s)*(pseudoJacobiFinitePolynomial s.val N s.property j)^2) := by
    have hp : RationalPolynomialOnPositive (fun s : PositiveParameter =>
        pseudoJacobiFinitePolynomial s.val N s.property j) := by
      exact rationalPolynomialOnPositive_pseudoJacobiPolynomial N j.val (Nat.le_of_lt j.isLt)
    exact (RationalPolynomialOnPositive.C (rationalOnPositive_pseudoJacobiNormRatio N hN j)).mul (hp.pow 2)
  have heq : pseudoJacobiScaledKernelPolynomial N hN =
      (fun s : PositiveParameter => ∑ j : Fin N, C (pseudoJacobiNormRatio N hN j s)*
        (pseudoJacobiFinitePolynomial s.val N s.property j)^2) := by
    funext s
    exact pseudoJacobiScaledKernelPolynomial_eq_sum N hN s
  rw [heq]
  exact RationalPolynomialOnPositive.finset_sum Finset.univ _ (fun j _ => hterm j)

end CauchyMoments
end
