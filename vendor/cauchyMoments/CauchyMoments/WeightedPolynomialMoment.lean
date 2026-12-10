/- Polynomiality of normalized weighted-polynomial moments on the positive half-line. -/
module
public import CauchyMoments.MomentBasis
public import CauchyMoments.QuadraticBeta
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized weighted-polynomial moments

For fixed s,m,p with Re(s)>0 and degree(p)≤m, the explicit polynomial
`betaMomentPolynomial s hs m p` represents the Gamma-normalized integral
throughout -1/2<Re(k)<Re(s)-1/2. Every monomial is proved integrable before
finite-sum interchange. The integral is on the positive half-line; its factor
1/2 is retained. No matrix density or random-matrix moment identity is assumed.
-/

public section
noncomputable section
open Polynomial MeasureTheory Set
namespace CauchyMoments

private theorem weightedPolynomial_expansion (s k : ℂ) (m : ℕ) (p : ℂ[X])
    (hp : p.natDegree ≤ m) (x : ℝ) (hx : 0 < x) :
    (x:ℂ)^(2*k) * p.eval ((x:ℂ)^2) * (1+(x:ℂ)^2)^(-(s+(m:ℂ))) =
      ∑ j ∈ Finset.range (m+1), p.coeff j *
        ((x:ℂ)^(2*k+2*(j:ℂ)) * (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) := by
  have hp' := p.as_sum_range_C_mul_X_pow' (n := m+1) (by omega)
  have heval : p.eval ((x:ℂ)^2) =
      ∑ j ∈ Finset.range (m+1), p.coeff j * ((x:ℂ)^2)^j := by
    conv_lhs => rw [hp']
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [heval, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hxC : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [Complex.cpow_add _ _ hxC, Complex.cpow_mul_nat, Complex.cpow_ofNat]
  ring

private theorem monomial_parameters (s k : ℂ) (m j : ℕ) (hj : j ≤ m)
    (hk : -1/2 < k.re) (hsk : k.re < s.re - 1/2) :
    0 < (k+(j:ℂ)+1/2).re ∧
      0 < (s+(m:ℂ)-(k+(j:ℂ)+1/2)).re := by
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j:ℝ) ≤ m := by exact_mod_cast hj
  constructor <;> norm_num [Complex.add_re, Complex.sub_re] <;> linarith

private theorem integrableOn_evenMonomial (s k : ℂ) (m j : ℕ) (hj : j ≤ m)
    (hk : -1/2 < k.re) (hsk : k.re < s.re-1/2) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*k+2*(j:ℂ)) *
      (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) (Ioi 0) := by
  obtain ⟨ha,hb⟩ := monomial_parameters s k m j hj hk hsk
  have h := integrableOn_quadraticBeta (k+(j:ℂ)+1/2) (s+(m:ℂ)) ha hb
  convert h using 1
  funext x
  rw [show 2*(k+(j:ℂ)+1/2)-1 = 2*k+2*(j:ℂ) by ring]

private theorem integral_evenMonomial (s k : ℂ) (m j : ℕ) (hj : j ≤ m)
    (hk : -1/2 < k.re) (hsk : k.re < s.re-1/2) :
    (∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k+2*(j:ℂ)) *
      (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) =
    (Complex.Gamma (k+1/2) * Complex.Gamma (s-k-1/2)) *
      (gammaMomentBasis s j (m-j)).eval k / (2*Complex.Gamma (s+(m:ℂ))) := by
  obtain ⟨ha,hb⟩ := monomial_parameters s k m j hj hk hsk
  have h := integral_quadraticBeta (k+(j:ℂ)+1/2) (s+(m:ℂ)) ha hb
  rw [show 2*(k+(j:ℂ)+1/2)-1 = 2*k+2*(j:ℂ) by ring] at h
  have hk' : 0 < (k+1/2).re := by norm_num; linarith
  have hsk' : 0 < (s-k-1/2).re := by norm_num [Complex.sub_re]; linarith
  have hbasis := gammaMomentBasis_eval_eq_gamma_ratio s k j (m-j) hk' hsk'
  have hden := mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hk')
    (Complex.Gamma_ne_zero_of_re_pos hsk')
  have hnum := (eq_div_iff hden).mp hbasis
  have harg : s+(m:ℂ)-(k+1/2+(j:ℂ)) = s-k-1/2+((m-j:ℕ):ℂ) := by
    rw [Nat.cast_sub hj]
    ring
  rw [show k+(j:ℂ)+1/2 = k+1/2+(j:ℂ) by ring, harg] at h
  rw [h, ← hnum]
  ring

theorem integrableOn_weightedPolynomialMoment (s : ℂ) (_hs : 0 < s.re) (m : ℕ)
    (p : ℂ[X]) (hp : p.natDegree ≤ m) (k : ℂ)
    (hk : -1/2 < k.re) (hsk : k.re < s.re-1/2) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*k) * p.eval ((x:ℂ)^2) *
      (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) (Ioi 0) := by
  have hi : IntegrableOn (fun x : ℝ => ∑ j ∈ Finset.range (m+1), p.coeff j *
      ((x:ℂ)^(2*k+2*(j:ℂ)) * (1+(x:ℂ)^2)^(-(s+(m:ℂ))))) (Ioi 0) := by
    apply integrable_finsetSum
    intro j hj
    exact (integrableOn_evenMonomial s k m j (by simpa only
      [Finset.mem_range, Nat.lt_succ_iff] using hj) hk hsk).const_mul _
  exact hi.congr_fun (fun x hx => (weightedPolynomial_expansion s k m p hp x hx).symm)
    measurableSet_Ioi

theorem integral_weightedPolynomialMoment (s : ℂ) (hs : 0 < s.re) (m : ℕ)
    (p : ℂ[X]) (hp : p.natDegree ≤ m) (k : ℂ)
    (hk : -1/2 < k.re) (hsk : k.re < s.re-1/2) :
    (∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k) * p.eval ((x:ℂ)^2) *
      (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) =
    (Complex.Gamma (k+1/2) * Complex.Gamma (s-k-1/2)) *
      (betaMomentPolynomial s hs m p).eval k := by
  calc
    _ = ∫ x : ℝ in Ioi 0, ∑ j ∈ Finset.range (m+1), p.coeff j *
        ((x:ℂ)^(2*k+2*(j:ℂ)) * (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact weightedPolynomial_expansion s k m p hp x hx
    _ = ∑ j ∈ Finset.range (m+1), ∫ x : ℝ in Ioi 0, p.coeff j *
        ((x:ℂ)^(2*k+2*(j:ℂ)) * (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) := by
      apply integral_finsetSum
      intro j hj
      exact (integrableOn_evenMonomial s k m j (by simpa only
        [Finset.mem_range, Nat.lt_succ_iff] using hj) hk hsk).const_mul _
    _ = ∑ j ∈ Finset.range (m+1), p.coeff j *
        ((Complex.Gamma (k+1/2) * Complex.Gamma (s-k-1/2)) *
          (gammaMomentBasis s j (m-j)).eval k / (2*Complex.Gamma (s+(m:ℂ)))) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, integral_evenMonomial s k m j (by simpa only
        [Finset.mem_range, Nat.lt_succ_iff] using hj) hk hsk]
    _ = _ := by
      simp only [betaMomentPolynomial, eval_mul, eval_C, eval_finsetSum]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [div_eq_mul_inv]
      ring

theorem normalized_weightedPolynomialMoment (s : ℂ) (hs : 0 < s.re) (m : ℕ)
    (p : ℂ[X]) (hp : p.natDegree ≤ m) (k : ℂ)
    (hk : -1/2 < k.re) (hsk : k.re < s.re-1/2) :
    (∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k) * p.eval ((x:ℂ)^2) *
      (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) /
      (Complex.Gamma (k+1/2) * Complex.Gamma (s-k-1/2)) =
    (betaMomentPolynomial s hs m p).eval k := by
  rw [integral_weightedPolynomialMoment s hs m p hp k hk hsk]
  have hk' : 0 < (k+1/2).re := by norm_num; linarith
  have hsk' : 0 < (s-k-1/2).re := by norm_num [Complex.sub_re]; linarith
  exact mul_div_cancel_left₀ _
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hk') (Complex.Gamma_ne_zero_of_re_pos hsk'))

theorem exists_polynomial_normalized_weightedPolynomialMoment
    (s : ℂ) (hs : 0 < s.re) (m : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ m) :
    ∃ q : ℂ[X], q.natDegree ≤ m ∧ ∀ k : ℂ,
      -1/2 < k.re → k.re < s.re-1/2 →
      (∫ x : ℝ in Ioi 0, (x:ℂ)^(2*k) * p.eval ((x:ℂ)^2) *
        (1+(x:ℂ)^2)^(-(s+(m:ℂ)))) /
        (Complex.Gamma (k+1/2) * Complex.Gamma (s-k-1/2)) = q.eval k := by
  refine ⟨betaMomentPolynomial s hs m p, natDegree_betaMomentPolynomial_le s hs m p, ?_⟩
  intro k hk hsk
  exact normalized_weightedPolynomialMoment s hs m p hp k hk hsk

end CauchyMoments
end
