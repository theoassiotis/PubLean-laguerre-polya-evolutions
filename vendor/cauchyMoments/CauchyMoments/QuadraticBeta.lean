/- Quadratic beta integrals underlying equation (34), arXiv:2009.04752v2. -/
module
public import CauchyMoments.BetaPrime
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Quadratic beta integrals on the positive half-line

The square substitution is proved for actual complex Lebesgue integrals.
The final roots include integrability and the Gamma evaluation under the
exact endpoint inequalities Re(a)>0 and Re(v-a)>0. The unconditional
change-of-variable helper uses Lean's ordinary total Bochner integral; it
is not an assertion of convergence outside these inequalities.
-/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem quadraticBeta_substitution_integrand (a v : ℂ) {x : ℝ} (hx : 0 < x) :
    (2 * x) • (((x ^ 2 : ℝ) : ℂ) ^ (a - 1) *
      (1 + ((x ^ 2 : ℝ) : ℂ)) ^ (-v)) =
    (2 : ℂ) * ((x : ℂ) ^ (2*a-1) * (1+(x:ℂ)^2)^(-v)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hp : ((x : ℂ)^2)^(a-1) = (x : ℂ)^(2*a-2) := by
    rw [pow_two, Complex.mul_cpow_ofReal_nonneg hx.le hx.le,
      ← Complex.cpow_add _ _ hx0]
    congr 1
    ring
  have hm : (x : ℂ) * (x : ℂ)^(2*a-2) = (x : ℂ)^(2*a-1) := by
    calc
      _ = (x : ℂ)^((1:ℂ)+(2*a-2)) := by
        rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
      _ = _ := by congr 1; ring
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow, hp]
  rw [mul_assoc, ← mul_assoc (x : ℂ), hm]

theorem integral_square_substitution (g : ℝ → ℂ) :
    (∫ x in Ioi (0 : ℝ), (2*x) • g (x^2)) = ∫ t in Ioi (0 : ℝ), g t := by
  simpa only [show |(2:ℝ)| = 2 by norm_num, Real.rpow_two,
    show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] using
    (integral_comp_rpow_Ioi g (p := 2) (by norm_num))

theorem integrableOn_square_substitution_iff (g : ℝ → ℂ) :
    IntegrableOn (fun x : ℝ => (2*x) • g (x^2)) (Ioi 0) ↔
      IntegrableOn g (Ioi 0) := by
  simpa only [show |(2:ℝ)| = 2 by norm_num, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two] using
    (integrableOn_Ioi_comp_rpow_iff g (p := 2) (by norm_num))

theorem integrableOn_quadraticBeta_iff (a v : ℂ) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) (Ioi 0) ↔
    IntegrableOn (fun t : ℝ => (t:ℂ)^(a-1)*(1+(t:ℂ))^(-v)) (Ioi 0) := by
  let g : ℝ → ℂ := fun t => (t:ℂ)^(a-1)*(1+(t:ℂ))^(-v)
  have heq : EqOn (fun x : ℝ => (2*x) • g (x^2))
      (fun x : ℝ => (2:ℂ)*((x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v))) (Ioi 0) := by
    intro x hx
    exact quadraticBeta_substitution_integrand a v hx
  have hi := integrableOn_congr_fun (μ := volume) heq measurableSet_Ioi
  have hc : IntegrableOn (fun x : ℝ => (2:ℂ)*((x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)))
      (Ioi 0) ↔ IntegrableOn (fun x : ℝ => (x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) (Ioi 0) :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)) _
  exact hc.symm.trans (hi.symm.trans (integrableOn_square_substitution_iff g))

theorem integral_quadraticBeta_eq_half (a v : ℂ) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) =
      (∫ t in Ioi (0:ℝ), (t:ℂ)^(a-1)*(1+(t:ℂ))^(-v)) / 2 := by
  let g : ℝ → ℂ := fun t => (t:ℂ)^(a-1)*(1+(t:ℂ))^(-v)
  have heq : (∫ x in Ioi (0:ℝ), (2*x) • g (x^2)) =
      2*(∫ x in Ioi (0:ℝ), (x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) := by
    calc
      _ = ∫ x in Ioi (0:ℝ), (2:ℂ)*((x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact quadraticBeta_substitution_integrand a v hx
      _ = _ := integral_const_mul _ _
  have h := integral_square_substitution g
  rw [heq] at h
  apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
  rw [mul_comm]
  exact h

theorem integrableOn_quadraticBeta (a v : ℂ) (ha : 0 < a.re) (hv : 0 < (v-a).re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) (Ioi 0) := by
  apply (integrableOn_quadraticBeta_iff a v).mpr
  have h := integrableOn_betaPrime a (v-a) ha hv
  simpa only [show -a-(v-a) = -v by ring] using h

theorem integral_quadraticBeta (a v : ℂ) (ha : 0 < a.re) (hv : 0 < (v-a).re) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(2*a-1)*(1+(x:ℂ)^2)^(-v)) =
      Complex.Gamma a * Complex.Gamma (v-a) / (2 * Complex.Gamma v) := by
  rw [integral_quadraticBeta_eq_half]
  have h := integral_betaPrime a (v-a) ha hv
  simp only [show -a-(v-a) = -v by ring, show a+(v-a) = v by ring] at h
  rw [h, div_div, mul_comm (Complex.Gamma v) 2]

/-! ## Source equation (34), including its exact monomial convergence bounds -/

theorem integrableOn_source_monomial (s : ℝ) (N : ℕ) (k : ℂ) (l : ℝ)
    (hlo : -1-l/2 < k.re) (hhi : k.re < s+(N:ℝ)-1-l/2) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*k+1+(l:ℂ)) /
      (1+(x:ℂ)^2)^((s:ℂ)+(N:ℂ))) (Ioi 0) := by
  have ha : 0 < (k+1+(l:ℂ)/2).re := by
    norm_num only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.ofReal_re]
    linarith
  have hv : 0 < (((s:ℂ)+(N:ℂ))-(k+1+(l:ℂ)/2)).re := by
    norm_num only [Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.natCast_re]
    linarith
  have h := integrableOn_quadraticBeta (k+1+(l:ℂ)/2) ((s:ℂ)+(N:ℂ)) ha hv
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  change (x:ℂ)^(2*(k+1+(l:ℂ)/2)-1) *
      (1+(x:ℂ)^2)^(-((s:ℂ)+(N:ℂ))) =
    (x:ℂ)^(2*k+1+(l:ℂ)) / (1+(x:ℂ)^2)^((s:ℂ)+(N:ℂ))
  rw [show 2*(k+1+(l:ℂ)/2)-1 = 2*k+1+(l:ℂ) by ring,
    Complex.cpow_neg, div_eq_mul_inv]

theorem integral_source_monomial (s : ℝ) (N : ℕ) (k : ℂ) (l : ℝ)
    (hlo : -1-l/2 < k.re) (hhi : k.re < s+(N:ℝ)-1-l/2) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(2*k+1+(l:ℂ)) /
      (1+(x:ℂ)^2)^((s:ℂ)+(N:ℂ))) =
    Complex.Gamma (k+1+(l:ℂ)/2) *
      Complex.Gamma ((s:ℂ)+(N:ℂ)-k-1-(l:ℂ)/2) /
      (2*Complex.Gamma ((s:ℂ)+(N:ℂ))) := by
  have ha : 0 < (k+1+(l:ℂ)/2).re := by
    norm_num only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.ofReal_re]
    linarith
  have hv : 0 < (((s:ℂ)+(N:ℂ))-(k+1+(l:ℂ)/2)).re := by
    norm_num only [Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.natCast_re]
    linarith
  have h := integral_quadraticBeta (k+1+(l:ℂ)/2) ((s:ℂ)+(N:ℂ)) ha hv
  rw [show 2*(k+1+(l:ℂ)/2)-1 = 2*k+1+(l:ℂ) by ring,
    show (s:ℂ)+(N:ℂ)-(k+1+(l:ℂ)/2) = (s:ℂ)+(N:ℂ)-k-1-(l:ℂ)/2 by ring] at h
  simpa only [Complex.cpow_neg, div_eq_mul_inv] using h

theorem source_odd_monomial_bounds (s : ℝ) (N j : ℕ) (k : ℂ)
    (hj : j < N) (hlo : -1/2 < k.re) (hhi : k.re < s-1/2) :
    -1-(2*(j:ℝ)+1)/2 < k.re ∧
      k.re < s+(N:ℝ)-1-(2*(j:ℝ)+1)/2 := by
  have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hjN : (j:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  constructor <;> linarith

theorem integrableOn_source_odd_monomial (s : ℝ) (N j : ℕ) (k : ℂ)
    (hj : j < N) (hlo : -1/2 < k.re) (hhi : k.re < s-1/2) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(2*k+1+((2*(j:ℝ)+1 : ℝ):ℂ)) /
      (1+(x:ℂ)^2)^((s:ℂ)+(N:ℂ))) (Ioi 0) := by
  obtain ⟨hl, hh⟩ := source_odd_monomial_bounds s N j k hj hlo hhi
  exact integrableOn_source_monomial s N k (2*(j:ℝ)+1) hl hh

theorem integral_source_odd_monomial (s : ℝ) (N j : ℕ) (k : ℂ)
    (hj : j < N) (hlo : -1/2 < k.re) (hhi : k.re < s-1/2) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(2*k+1+((2*(j:ℝ)+1 : ℝ):ℂ)) /
      (1+(x:ℂ)^2)^((s:ℂ)+(N:ℂ))) =
    Complex.Gamma (k+1+((2*(j:ℝ)+1 : ℝ):ℂ)/2) *
      Complex.Gamma ((s:ℂ)+(N:ℂ)-k-1-((2*(j:ℝ)+1 : ℝ):ℂ)/2) /
      (2*Complex.Gamma ((s:ℂ)+(N:ℂ))) := by
  obtain ⟨hl, hh⟩ := source_odd_monomial_bounds s N j k hj hlo hhi
  exact integral_source_monomial s N k (2*(j:ℝ)+1) hl hh

end CauchyMoments
end
