module

public import OrbitalBeta.Foundations.InfinityUniqueness
public import OrbitalBeta.Foundations.CanonicalCoefficients
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
Canonical-product identification for existing derivative-consistent arrays.
Source: Assiotis–Najnudel arXiv:1905.08684v2, Theorem 1.13, theta=infinity.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology PowerSeries
namespace OrbitalBeta.Foundations
open Draft

private def canonicalLinear (ω : Omega) (m : ℕ) : ℝ :=
  -ω.gamma1 + (∑ k ∈ Finset.range m, ω.alphaPlus k) - ∑ k ∈ Finset.range m, ω.alphaMinus k

private def canonicalExponent (ω : Omega) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.C (canonicalLinear ω m) * PowerSeries.X +
    PowerSeries.C (-ω.gamma2 / 2) * PowerSeries.X^2

private def canonicalRoots (ω : Omega) (m : ℕ) : PowerSeries ℝ :=
  ∏ k ∈ Finset.range m,
    ((1 - PowerSeries.C (ω.alphaPlus k) * PowerSeries.X) *
      (1 + PowerSeries.C (ω.alphaMinus k) * PowerSeries.X))

private def canonicalSeries (ω : Omega) (m : ℕ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (canonicalExponent ω m) * canonicalRoots ω m

private theorem canonicalExponent_constant (ω : Omega) (m : ℕ) :
    PowerSeries.constantCoeff (canonicalExponent ω m) = 0 := by
  simp [canonicalExponent]

private theorem canonicalExponent_hasSubst (ω : Omega) (m : ℕ) :
    PowerSeries.HasSubst (canonicalExponent ω m) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (canonicalExponent_constant ω m)

private theorem canonicalExponent_derivative (ω : Omega) (m : ℕ) :
    PowerSeries.derivative (canonicalExponent ω m) =
      PowerSeries.C (canonicalLinear ω m) + PowerSeries.C (-ω.gamma2) * PowerSeries.X := by
  simp only [canonicalExponent, map_add, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, PowerSeries.derivative_pow, mul_zero, add_zero,
    mul_one, Nat.cast_two, pow_one, Nat.add_one_sub_one, smul_eq_mul]
  have hC : PowerSeries.C (-ω.gamma2 / 2) * (2 : PowerSeries ℝ) = PowerSeries.C (-ω.gamma2) := by
    calc
      _ = PowerSeries.C (-ω.gamma2 / 2) * PowerSeries.C 2 :=
        congrArg (fun z : PowerSeries ℝ => PowerSeries.C (-ω.gamma2 / 2) * z)
          (map_ofNat PowerSeries.C 2).symm
      _ = PowerSeries.C ((-ω.gamma2 / 2) * 2) := (map_mul PowerSeries.C _ _).symm
      _ = _ := by congr 1; ring
  rw [← mul_assoc, hC]

private def rootLogDerivative (r : ℝ) : PowerSeries ℝ :=
  PowerSeries.C (-r) * (1 - PowerSeries.C r * PowerSeries.X)⁻¹

private theorem root_inverse (r : ℝ) :
    (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ)⁻¹ =
      PowerSeries.mk (fun n => r^n) := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr
  have h := congrArg (PowerSeries.rescale r) (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
  simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_mk, Pi.one_apply,
    mul_one, PowerSeries.rescale_X] using h

private theorem coeff_rootLogDerivative (r : ℝ) (n : ℕ) :
    PowerSeries.coeff n (rootLogDerivative r) = -(r^(n + 1)) := by
  rw [rootLogDerivative, root_inverse, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [pow_succ]
  ring

private theorem derivative_linear_root (r : ℝ) :
    PowerSeries.derivative (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ) =
      (1 - PowerSeries.C r * PowerSeries.X) * rootLogDerivative r := by
  simp only [map_sub, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_zero,
    add_zero, mul_one, zero_sub]
  rw [rootLogDerivative]
  calc
    -PowerSeries.C r = PowerSeries.C (-r) * 1 := by simp
    _ = PowerSeries.C (-r) * ((1 - PowerSeries.C r * PowerSeries.X) *
        (1 - PowerSeries.C r * PowerSeries.X)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ (by simp)]
    _ = _ := by ring

private def canonicalLogDerivative (ω : Omega) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.C (canonicalLinear ω m) + PowerSeries.C (-ω.gamma2) * PowerSeries.X +
    ∑ k ∈ Finset.range m,
      (rootLogDerivative (ω.alphaPlus k) + rootLogDerivative (-ω.alphaMinus k))

private theorem derivative_canonicalRoots (ω : Omega) (m : ℕ) :
    PowerSeries.derivative (canonicalRoots ω m) = canonicalRoots ω m *
      ∑ k ∈ Finset.range m,
        (rootLogDerivative (ω.alphaPlus k) + rootLogDerivative (-ω.alphaMinus k)) := by
  induction m with
  | zero => simp [canonicalRoots]
  | succ m ih =>
      simp only [canonicalRoots, Finset.prod_range_succ] at ih ⊢
      rw [Derivation.leibniz, ih, Derivation.leibniz]
      have hm := derivative_linear_root (-ω.alphaMinus m)
      simp only [map_neg, neg_mul, sub_neg_eq_add] at hm
      rw [derivative_linear_root, hm, Finset.sum_range_succ]
      simp only [smul_eq_mul]
      ring

private theorem derivative_canonicalSeries (ω : Omega) (m : ℕ) :
    PowerSeries.derivative (canonicalSeries ω m) =
      canonicalSeries ω m * canonicalLogDerivative ω m := by
  rw [canonicalSeries, Derivation.leibniz,
    PowerSeries.derivative_subst (canonicalExponent_hasSubst ω m), PowerSeries.derivative_exp,
    canonicalExponent_derivative, derivative_canonicalRoots]
  simp only [smul_eq_mul, canonicalLogDerivative]
  ring

/-- Finite canonical power data: centering and Gaussian variance affect the first two orders. -/
def finiteCanonicalPower (ω : Omega) (m p : ℕ) : ℝ :=
  if p = 1 then ω.gamma1 else if p = 2 then
    ω.gamma2 + (∑ k ∈ Finset.range m, (ω.alphaPlus k)^2) +
      ∑ k ∈ Finset.range m, (ω.alphaMinus k)^2 else
    (∑ k ∈ Finset.range m, (ω.alphaPlus k)^p) +
      ∑ k ∈ Finset.range m, (-ω.alphaMinus k)^p

private theorem coeff_canonicalLogDerivative (ω : Omega) (m n : ℕ) :
    PowerSeries.coeff n (canonicalLogDerivative ω m) = -finiteCanonicalPower ω m (n + 1) := by
  simp only [canonicalLogDerivative, map_add, map_sum, coeff_rootLogDerivative,
    PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  cases n with
  | zero =>
      simp only [finiteCanonicalPower, canonicalLinear, Nat.zero_add, ite_true,
        pow_one, neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      norm_num
  | succ n =>
      cases n with
      | zero =>
          norm_num [finiteCanonicalPower, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          ring
      | succ n =>
          have hn0 : n + 1 + 1 ≠ 0 := by omega
          have hn1 : n + 1 + 1 ≠ 1 := by omega
          have hnp1 : n + 1 + 1 + 1 ≠ 1 := by omega
          have hnp2 : n + 1 + 1 + 1 ≠ 2 := by omega
          simp only [hn0, hn1, hnp1, hnp2, ite_false, zero_add, finiteCanonicalPower,
            Finset.sum_add_distrib, Finset.sum_neg_distrib]
          ring

theorem tendsto_finiteCanonicalPower (ω : Omega) (p : ℕ) (hp : 0 < p) :
    Tendsto (fun m => finiteCanonicalPower ω m p) atTop (𝓝 (boundaryPowerSum ω p)) := by
  by_cases hp1 : p = 1
  · subst p
    simp only [finiteCanonicalPower, boundaryPowerSum_one, ite_true]
    exact tendsto_const_nhds
  by_cases hp2 : p = 2
  · subst p
    simpa only [finiteCanonicalPower, boundaryPowerSum_two, ite_eq_right (by omega : 2 ≠ 1),
      ite_true, Omega.delta] using
      (tendsto_const_nhds.add ω.plus_sq_summable.tendsto_sum_tsum_nat).add
        ω.minus_sq_summable.tendsto_sum_tsum_nat
  · have hpge : 2 ≤ p := by omega
    simpa only [finiteCanonicalPower, boundaryPowerSum, ite_eq_right hp1, ite_eq_right hp2] using
      (summable_alphaPlus_pow ω hpge).tendsto_sum_tsum_nat.add
        (summable_neg_alphaMinus_pow ω hpge).tendsto_sum_tsum_nat

private theorem tendsto_coeff_canonicalLogDerivative (ω : Omega) (n : ℕ) :
    Tendsto (fun m => PowerSeries.coeff n (canonicalLogDerivative ω m)) atTop
      (𝓝 (-boundaryPowerSum ω (n + 1))) := by
  simpa only [coeff_canonicalLogDerivative] using
    (tendsto_finiteCanonicalPower ω (n + 1) (by omega)).neg

private theorem coeff_exp_subst_polynomial (P : Polynomial ℝ) (hP : P.coeff 0 = 0)
    (j k : ℕ) (hk : k ≤ j) :
    PowerSeries.coeff k ((PowerSeries.exp ℝ).subst (P : PowerSeries ℝ)) =
      (∑ i ∈ Finset.range (j + 1), Polynomial.C (1 / (Nat.factorial i : ℝ)) * P^i).coeff k := by
  have hconst : PowerSeries.constantCoeff (P : PowerSeries ℝ) = 0 := by
    simpa only [Polynomial.constantCoeff_coe] using hP
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hconst)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) ?_]
  · simp only [PowerSeries.coeff_exp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      smul_eq_mul, map_div₀, map_one, map_natCast, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  · intro i hi
    apply Finset.mem_range.mpr
    by_contra hnot
    have hik : k < i := by omega
    have hz : PowerSeries.coeff k ((P : PowerSeries ℝ)^i) = 0 :=
      PowerSeries.coeff_of_lt_order k ((by exact_mod_cast hik : (k : ℕ∞) < i).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero i hconst))
    exact hi (by change _ • _ = 0; rw [hz, smul_zero])

private theorem canonicalExponent_eq_coe (ω : Omega) (m : ℕ) :
    canonicalExponent ω m =
      ((Polynomial.C (canonicalLinear ω m) * Polynomial.X +
        Polynomial.C (-ω.gamma2 / 2) * Polynomial.X^2 : Polynomial ℝ) : PowerSeries ℝ) := by
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_pow, canonicalExponent]

private theorem canonicalRoots_eq_coe (ω : Omega) (m : ℕ) :
    canonicalRoots ω m =
      ((∏ k ∈ Finset.range m,
        ((1 - Polynomial.C (ω.alphaPlus k) * Polynomial.X) *
          (1 + Polynomial.C (ω.alphaMinus k) * Polynomial.X)) : Polynomial ℝ) : PowerSeries ℝ) := by
  change _ = Polynomial.coeToPowerSeries.ringHom _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]

 
private theorem finiteGeneratingCoefficient_eq_coeff (ω : Omega) (m j : ℕ) :
    finiteGeneratingCoefficient ω m j = PowerSeries.coeff j (canonicalSeries ω m) := by
  rw [canonicalSeries, canonicalExponent_eq_coe, canonicalRoots_eq_coe, PowerSeries.coeff_mul]
  unfold finiteGeneratingCoefficient
  change ((_ : Polynomial ℝ) * _).coeff j = _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have htj : t.1 ≤ j := (Finset.mem_antidiagonal.mp ht).symm ▸ Nat.le_add_right _ _
  rw [coeff_exp_subst_polynomial _ (by simp) j t.1 htj, Polynomial.coeff_coe]
  rfl

private theorem sum_antidiagonal_shift (F : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ Finset.antidiagonal n, F t.1 (t.2 + 1)) = F 0 (n + 1) +
      ∑ t ∈ (Finset.antidiagonal (n + 1)).filter (fun t => t.1 ∈ Set.Ioo 0 (n + 1)),
        F t.1 t.2 := by
  have hzero : (Finset.antidiagonal n).filter (fun t => ¬0 < t.1) = {(0, n)} := by
    ext t
    rcases t with ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hbijeq : (∑ t ∈ (Finset.antidiagonal n).filter (fun t => 0 < t.1), F t.1 (t.2 + 1)) =
      ∑ t ∈ (Finset.antidiagonal (n + 1)).filter (fun t => t.1 ∈ Set.Ioo 0 (n + 1)), F t.1 t.2 := by
    refine Finset.sum_bij (fun t _ => (t.1, t.2 + 1)) ?_ ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have ht'' := Finset.mem_antidiagonal.mp ht'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by simp; omega), by simp; omega⟩
    · intro t ht u hu htu
      have h1 := congrArg Prod.fst htu
      have h2 := congrArg Prod.snd htu
      apply Prod.ext
      · exact h1
      · exact Nat.add_right_cancel h2
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have ht'' := Finset.mem_antidiagonal.mp ht'.1
      rcases ht'.2 with ⟨ht0, htN⟩
      refine ⟨(t.1, t.2 - 1), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_antidiagonal.mpr (by simp; omega), by simp; exact ht0⟩
      · apply Prod.ext
        · rfl
        · change t.2 - 1 + 1 = t.2
          omega
    · intro t _
      rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal n)
    (fun t => 0 < t.1) (fun t => F t.1 (t.2 + 1))
  rw [hzero, Finset.sum_singleton, hbijeq] at hsplit
  simpa only [add_comm] using hsplit.symm

private theorem derivativeCoefficients_convolution (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) {ω : Omega} (hω : OVLimit a ω)
    (n : ℕ) :
    derivativeCoefficients a (n + 1) * ((n + 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.antidiagonal n,
        derivativeCoefficients a t.1 * (-boundaryPowerSum ω (t.2 + 1)) := by
  have hnew := derivativeCoefficients_newton_boundary a ha hω (n + 1) (by omega)
  have hs := sum_antidiagonal_shift
    (fun j k => derivativeCoefficients a j * boundaryPowerSum ω k) n
  simp only [derivativeCoefficients_zero, one_mul] at hs
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

private theorem canonicalSeries_constant (ω : Omega) (m : ℕ) :
    PowerSeries.coeff 0 (canonicalSeries ω m) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, canonicalSeries, map_mul]
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (canonicalExponent_constant ω m)]
  simp [canonicalRoots]

private theorem tendsto_coeff_canonicalSeries (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) {ω : Omega} (hω : OVLimit a ω) :
    ∀ j, Tendsto (fun m => PowerSeries.coeff j (canonicalSeries ω m)) atTop
      (𝓝 (derivativeCoefficients a j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      cases j with
      | zero =>
          simp only [canonicalSeries_constant, derivativeCoefficients_zero]
          exact tendsto_const_nhds
      | succ n =>
          have hsum : Tendsto (fun m => ∑ t ∈ Finset.antidiagonal n,
              PowerSeries.coeff t.1 (canonicalSeries ω m) * PowerSeries.coeff t.2 (canonicalLogDerivative ω m))
              atTop (𝓝 (∑ t ∈ Finset.antidiagonal n,
                derivativeCoefficients a t.1 * (-boundaryPowerSum ω (t.2 + 1)))) := by
            apply tendsto_finsetSum
            intro t ht
            have ht' := Finset.mem_antidiagonal.mp ht
            exact (ih t.1 (by omega)).mul (tendsto_coeff_canonicalLogDerivative ω t.2)
          rw [← derivativeCoefficients_convolution a ha hω n] at hsum
          have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hlim := hsum.div_const (((n + 1 : ℕ) : ℝ))
          simp only [mul_div_cancel_right₀ _ hn] at hlim
          apply hlim.congr'
          apply Eventually.of_forall
          intro m
          have hD := congrArg (PowerSeries.coeff n) (derivative_canonicalSeries ω m)
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hD
          have hD' : PowerSeries.coeff (n + 1) (canonicalSeries ω m) * ((n + 1 : ℕ) : ℝ) =
              ∑ t ∈ Finset.antidiagonal n, PowerSeries.coeff t.1 (canonicalSeries ω m) *
                PowerSeries.coeff t.2 (canonicalLogDerivative ω m) := by
            simpa only [Nat.cast_add, Nat.cast_one] using hD
          exact (eq_div_iff hn).mpr hD' |>.symm

/-- Every canonical coefficient converges to the actual shared polynomial coefficient. -/
theorem tendsto_finiteGeneratingCoefficient_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) {ω : Omega} (hω : OVLimit a ω)
    (j : ℕ) : Tendsto (fun m => finiteGeneratingCoefficient ω m j) atTop
      (𝓝 (derivativeCoefficients a j)) := by
  simpa only [finiteGeneratingCoefficient_eq_coeff] using tendsto_coeff_canonicalSeries a ha hω j

 
theorem deterministicBoundary_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) {ω : Omega} (hω : OVLimit a ω) :
    DeterministicBoundary ω (Measure.dirac a).toProbabilityMeasure := by
  apply deterministicBoundary_of_canonical_representation ω _ a (derivativeCoefficients a)
  · rfl
  · exact tendsto_finiteGeneratingCoefficient_of_derivative_consistent a ha hω
  · exact rowPolynomial_eq_infinityRowPolynomial_of_derivative_consistent a ha

end OrbitalBeta.Foundations
