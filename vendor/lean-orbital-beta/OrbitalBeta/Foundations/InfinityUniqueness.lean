module

public import OrbitalBeta.Foundations.InfinityOV

/-!
Uniqueness in Proposition 2.4 of Assiotis–Najnudel arXiv:1905.08684v2:
the O-V limit determines a derivative-consistent deterministic array.
-/
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

private theorem sign_mul_sign (j : ℕ) (x : ℝ) :
    (-1 : ℝ)^j * ((-1 : ℝ)^j * x) = x := by
  rw [← mul_assoc, ← mul_pow]
  simp

private theorem newton_leading_sign (p : ℕ) (x : ℝ) :
    ((-1 : ℝ)^(p + 1) * (p : ℝ)) * ((-1 : ℝ)^p * x) = -(p : ℝ) * x := by
  have hs : (-1 : ℝ)^p * (-1 : ℝ)^p = 1 := by rw [← mul_pow]; simp
  rw [pow_succ]
  calc
    ((-1 : ℝ)^p * -1 * (p : ℝ)) * ((-1 : ℝ)^p * x) =
        -((-1 : ℝ)^p * (-1 : ℝ)^p) * (p : ℝ) * x := by ring
    _ = -(p : ℝ) * x := by rw [hs]; ring

/-- The boundary power sums determine the shared coefficients by a triangular recurrence. -/
theorem derivativeCoefficients_newton_boundary (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) {ω : Omega} (hω : OVLimit a ω)
    (p : ℕ) (hp : 0 < p) :
    boundaryPowerSum ω p = -(p : ℝ) * derivativeCoefficients a p -
      ∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
        derivativeCoefficients a t.1 * boundaryPowerSum ω t.2 := by
  let s := (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p)
  have hlead : Tendsto (fun n => ((-1 : ℝ)^(p + 1) * (p : ℝ)) * normalizedElementary a n p)
      atTop (𝓝 (-(p : ℝ) * derivativeCoefficients a p)) := by
    simpa only [newton_leading_sign] using
      (tendsto_normalizedElementary_of_derivative_consistent a ha p).const_mul
        ((-1 : ℝ)^(p + 1) * (p : ℝ))
  have hsum : Tendsto (fun n => ∑ t ∈ s,
      ((-1 : ℝ)^t.1 * normalizedElementary a n t.1) * normalizedPowerSum a n t.2)
      atTop (𝓝 (∑ t ∈ s, derivativeCoefficients a t.1 * boundaryPowerSum ω t.2)) := by
    apply tendsto_finsetSum
    intro t ht
    have hmem := Finset.mem_filter.mp ht
    have hsum := Finset.mem_antidiagonal.mp hmem.1
    have htpos : 0 < t.2 := by
      have := hmem.2.2
      omega
    simpa only [sign_mul_sign] using
      ((tendsto_normalizedElementary_of_derivative_consistent a ha t.1).const_mul
        ((-1 : ℝ)^t.1)).mul (tendsto_normalizedPowerSum_of_ovLimit hω htpos)
  have hnew : Tendsto (fun n => normalizedPowerSum a n p) atTop
      (𝓝 (-(p : ℝ) * derivativeCoefficients a p -
        ∑ t ∈ s, derivativeCoefficients a t.1 * boundaryPowerSum ω t.2)) := by
    simpa only [s, ← normalizedPowerSum_newton a _ p hp] using hlead.sub hsum
  exact tendsto_nhds_unique (tendsto_normalizedPowerSum_of_ovLimit hω hp) hnew

/-- Equal O-V parameters force equality of all shared polynomial coefficients. -/
theorem derivativeCoefficients_eq_of_ovLimit (a b : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1)))
    (hb : ∀ n, b n = derivativeRow (n + 1) (b (n + 1)))
    {ω : Omega} (hωa : OVLimit a ω) (hωb : OVLimit b ω) :
    derivativeCoefficients a = derivativeCoefficients b := by
  funext p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      by_cases hp : p = 0
      · subst p
        rw [derivativeCoefficients_zero, derivativeCoefficients_zero]
      have hppos : 0 < p := Nat.pos_of_ne_zero hp
      have hA := derivativeCoefficients_newton_boundary a ha hωa p hppos
      have hB := derivativeCoefficients_newton_boundary b hb hωb p hppos
      have hs : (∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
          derivativeCoefficients a t.1 * boundaryPowerSum ω t.2) =
        ∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
          derivativeCoefficients b t.1 * boundaryPowerSum ω t.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        have htlt := (Finset.mem_filter.mp ht).2.2
        rw [ih t.1 htlt]
      rw [hs] at hA
      have hprod : -(p : ℝ) * derivativeCoefficients a p = -(p : ℝ) * derivativeCoefficients b p := by
        linarith
      have hpne : -(p : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp)
      exact mul_left_cancel₀ hpne hprod

/-- Proposition 2.4 uniqueness: one O-V limit labels at most one derivative-consistent array. -/
theorem derivative_consistent_array_eq_of_ovLimit (a b : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1)))
    (hb : ∀ n, b n = derivativeRow (n + 1) (b (n + 1)))
    {ω : Omega} (hωa : OVLimit a ω) (hωb : OVLimit b ω) : a = b := by
  have hc := derivativeCoefficients_eq_of_ovLimit a b ha hb hωa hωb
  funext n
  apply rowPolynomial_injective (n + 1)
  rw [rowPolynomial_eq_infinityRowPolynomial_of_derivative_consistent a ha,
    rowPolynomial_eq_infinityRowPolynomial_of_derivative_consistent b hb, hc]

end OrbitalBeta.Foundations
