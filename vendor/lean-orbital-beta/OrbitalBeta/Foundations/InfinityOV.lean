module

public import OrbitalBeta.Boundary.InfinityLinks
public import OrbitalBeta.Foundations.OVPowerSumsConverse
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
Deterministic derivative-consistent arrays, as in Proposition 2.4 of
Assiotis–Najnudel arXiv:1905.08684v2. No root distinctness is used.
-/
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

/-- The shared coefficients are read from the bottom constant terms. -/
def derivativeCoefficients (a : Draft.Array) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (rowPolynomial (a j)).coeff 0 / (Nat.factorial (j + 1) : ℝ)

@[simp] theorem derivativeCoefficients_zero (a : Draft.Array) : derivativeCoefficients a 0 = 1 := rfl

/-- Differentiation forces each reversed polynomial coefficient to have factorial scaling. -/
theorem coeff_rowPolynomial_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) :
    ∀ n j, j ≤ n + 1 →
      (rowPolynomial (a n)).coeff (n + 1 - j) =
        derivativeCoefficients a j * (Nat.factorial (n + 1) : ℝ) /
          (Nat.factorial (n + 1 - j) : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro j hj
      interval_cases j
      · simp only [derivativeCoefficients_zero, Nat.sub_zero, one_mul, div_self (by positivity :
          (Nat.factorial 1 : ℝ) ≠ 0)]
        simpa only [rowPolynomial_natDegree] using (rowPolynomial_monic (a 0)).coeff_natDegree
      · simp [derivativeCoefficients]
  | succ n ih =>
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        simp only [Nat.sub_zero, derivativeCoefficients_zero, one_mul, div_self (by positivity :
          (Nat.factorial (n + 1 + 1) : ℝ) ≠ 0)]
        simpa only [rowPolynomial_natDegree] using (rowPolynomial_monic (a (n + 1))).coeff_natDegree
      by_cases hjtop : j = n + 2
      · subst j
        simp [derivativeCoefficients]
        field_simp
      have hjlow : j ≤ n + 1 := by omega
      have hk : (n + 1 - j) + 1 = n + 2 - j := by omega
      have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (n + 1 - j))
        ((congrArg rowPolynomial (ha n)).trans (rowPolynomial_derivativeRow (n + 1) (a (n + 1))))
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, ih j hjlow, hk] at hcoeff
      have hfac : (Nat.factorial (n + 2 - j) : ℝ) =
          (n + 2 - j : ℕ) * (Nat.factorial (n + 1 - j) : ℝ) := by
        rw [← hk, Nat.factorial_succ, Nat.cast_mul]
      have hfn : (Nat.factorial (n + 1 - j) : ℝ) ≠ 0 := by positivity
      have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkj : ((n + 2 - j : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : n + 2 - j ≠ 0)
      change (rowPolynomial (a (n + 1))).coeff (n + 2 - j) =
        derivativeCoefficients a j * (Nat.factorial (n + 2) : ℝ) /
          (Nat.factorial (n + 2 - j) : ℝ)
      rw [hfac, Nat.factorial_succ]
      push_cast
      push_cast at hcoeff
      field_simp [hfn, hn, hkj] at hcoeff ⊢
      have hcast : ((n + 2 - j : ℕ) : ℝ) = ((n + 1 - j : ℕ) : ℝ) + 1 := by
        rw [← hk, Nat.cast_add, Nat.cast_one]
      rw [hcast]
      nlinarith

theorem coeff_infinityRowPolynomial_rev (c : ℕ → ℝ) (N j : ℕ)
    (hj : 0 < j) (hjN : j ≤ N) :
    (infinityRowPolynomial c N).coeff (N - j) =
      c j * (Nat.factorial N : ℝ) / (Nat.factorial (N - j) : ℝ) := by
  have hne : N - j ≠ N := by omega
  have hjpred : j - 1 + 1 = j := by omega
  simp only [infinityRowPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right hne, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (j - 1)]
  · simp only [hjpred, ite_true]
  · intro i hi hineq
    have hiN := Finset.mem_range.mp hi
    have hdiff : N - j ≠ N - (i + 1) := by omega
    exact ite_eq_right hdiff
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

theorem coeff_infinityRowPolynomial_top (c : ℕ → ℝ) (N : ℕ) :
    (infinityRowPolynomial c N).coeff N = 1 := by
  simp only [infinityRowPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hzero : ∑ i ∈ Finset.range N,
      (if N = N - (i + 1) then c (i + 1) * (Nat.factorial N : ℝ) /
        (Nat.factorial (N - (i + 1)) : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hiN := Finset.mem_range.mp hi
    exact ite_eq_right (by omega)
  rw [hzero, add_zero]

theorem coeff_infinityRowPolynomial_above (c : ℕ → ℝ) (N k : ℕ) (hk : N < k) :
    (infinityRowPolynomial c N).coeff k = 0 := by
  simp only [infinityRowPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right (by omega : k ≠ N), zero_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (by omega)

/-- A derivative-consistent array has one shared factorial-normalized coefficient sequence. -/
theorem rowPolynomial_eq_infinityRowPolynomial_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) (n : ℕ) :
    rowPolynomial (a n) = infinityRowPolynomial (derivativeCoefficients a) (n + 1) := by
  ext k
  by_cases hk : k ≤ n + 1
  · by_cases hkeq : k = n + 1
    · subst k
      rw [coeff_infinityRowPolynomial_top]
      simpa only [rowPolynomial_natDegree] using (rowPolynomial_monic (a n)).coeff_natDegree
    · have hj : 0 < n + 1 - k := by omega
      have hsub : n + 1 - (n + 1 - k) = k := by omega
      have hcoeff := coeff_rowPolynomial_of_derivative_consistent a ha n (n + 1 - k) (by omega)
      have hinf := coeff_infinityRowPolynomial_rev (derivativeCoefficients a) (n + 1)
        (n + 1 - k) hj (by omega)
      rw [hsub] at hcoeff hinf
      exact hcoeff.trans hinf.symm
  · rw [coeff_infinityRowPolynomial_above _ _ _ (by omega)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [rowPolynomial_natDegree]
    omega

/-- Elementary symmetric statistics of the normalized row. -/
def normalizedElementary (a : Draft.Array) (n k : ℕ) : ℝ :=
  MvPolynomial.aeval (fun i : Fin (n + 1) => (a n).val i / (n + 1 : ℕ))
    (MvPolynomial.esymm (Fin (n + 1)) ℝ k)

theorem aeval_esymm_div {σ : Type*} [Fintype σ] (f : σ → ℝ) (D : ℝ) (k : ℕ) :
    MvPolynomial.aeval (fun i => f i / D) (MvPolynomial.esymm σ ℝ k) =
      MvPolynomial.aeval f (MvPolynomial.esymm σ ℝ k) / D^k := by
  classical
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_div_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

/-- Vieta's formula, with multiplicity, in the row coefficient convention. -/
theorem aeval_esymm_row (a : Draft.Array) (n k : ℕ) (hk : k ≤ n + 1) :
    MvPolynomial.aeval (a n).val (MvPolynomial.esymm (Fin (n + 1)) ℝ k) =
      (-1 : ℝ)^k * (rowPolynomial (a n)).coeff (n + 1 - k) := by
  have hcard : (rowPolynomial (a n)).roots.card = (rowPolynomial (a n)).natDegree := by
    rw [rowPolynomial_roots, rowPolynomial_natDegree]
    simp
  have h := Polynomial.coeff_eq_esymm_roots_of_card hcard
    (k := n + 1 - k) (by rw [rowPolynomial_natDegree]; omega)
  rw [rowPolynomial_natDegree, (rowPolynomial_monic (a n)).leadingCoeff, one_mul,
    Nat.sub_sub_self hk, rowPolynomial_roots] at h
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hs : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by rw [← mul_pow]; simp
  rw [h, ← mul_assoc, hs, one_mul]

/-- The normalized elementary coefficients have the exact descending-factorial form. -/
theorem normalizedElementary_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) (n k : ℕ) (hk : k ≤ n + 1) :
    normalizedElementary a n k =
      ((-1 : ℝ)^k * derivativeCoefficients a k) *
        ((Nat.descFactorial (n + 1) k : ℝ) / ((n + 1 : ℕ) : ℝ)^k) := by
  rw [normalizedElementary, aeval_esymm_div, aeval_esymm_row a n k hk,
    coeff_rowPolynomial_of_derivative_consistent a ha n k hk]
  have hf : (Nat.factorial (n + 1) : ℝ) =
      (Nat.factorial (n + 1 - k) : ℝ) * (Nat.descFactorial (n + 1) k : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
  rw [hf]
  have hfn : (Nat.factorial (n + 1 - k) : ℝ) ≠ 0 := by positivity
  field_simp

/-- A fixed descending factorial divided by the corresponding power tends to one. -/
theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.descFactorial (n + 1) k : ℝ) / ((n + 1 : ℕ) : ℝ)^k)
      atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hinv : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      have hfactor : Tendsto (fun n : ℕ => 1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa only [mul_zero, sub_zero, mul_one_div] using tendsto_const_nhds.sub (hinv.const_mul (k : ℝ))
      have hmul := hfactor.mul ih
      simp only [one_mul] at hmul
      apply hmul.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + 1), pow_succ]
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

/-- All elementary symmetric statistics converge in a derivative-consistent array. -/
theorem tendsto_normalizedElementary_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) (k : ℕ) :
    Tendsto (fun n => normalizedElementary a n k) atTop
      (𝓝 ((-1 : ℝ)^k * derivativeCoefficients a k)) := by
  have h := (tendsto_descFactorial_div_pow k).const_mul
    ((-1 : ℝ)^k * derivativeCoefficients a k)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (normalizedElementary_of_derivative_consistent a ha n k (by omega)).symm

/-- Newton's identity evaluated on a normalized real row. -/
theorem normalizedPowerSum_newton (a : Draft.Array) (n p : ℕ) (hp : 0 < p) :
    normalizedPowerSum a n p =
      ((-1 : ℝ)^(p + 1) * (p : ℝ) * normalizedElementary a n p) -
        ∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
          ((-1 : ℝ)^t.1 * normalizedElementary a n t.1) * normalizedPowerSum a n t.2 := by
  have h := congrArg
    (MvPolynomial.aeval (fun i : Fin (n + 1) => (a n).val i / (n + 1 : ℕ)))
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin (n + 1)) ℝ p hp)
  simpa only [normalizedPowerSum, normalizedElementary, MvPolynomial.psum, map_sum,
    map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_X] using h

private theorem exists_limit_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, ∃ L : ℝ, Tendsto (f i) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 L) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa only [Finset.sum_empty] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))⟩
  | @insert i s hi ih =>
      obtain ⟨Li, hLi⟩ := hf i (Finset.mem_insert_self _ _)
      obtain ⟨Ls, hLs⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      exact ⟨Li + Ls, by simpa only [Finset.sum_insert hi] using hLi.add hLs⟩

/-- Newton's recurrence yields a finite limit for each normalized power sum. -/
theorem powerSumsConverge_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) : PowerSumsConverge a := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      let s := (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p)
      have hterms (t : ℕ × ℕ) (ht : t ∈ s) : ∃ L : ℝ,
          Tendsto (fun n => ((-1 : ℝ)^t.1 * normalizedElementary a n t.1) *
            normalizedPowerSum a n t.2) atTop (𝓝 L) := by
        have hmem := Finset.mem_filter.mp ht
        have hsum := Finset.mem_antidiagonal.mp hmem.1
        have htpos : 0 < t.2 := by
          have := hmem.2.2
          omega
        have htlt : t.2 < p := by
          have := hmem.2.1
          omega
        obtain ⟨L, hL⟩ := ih t.2 htlt htpos
        have hE := (tendsto_normalizedElementary_of_derivative_consistent a ha t.1).const_mul
          ((-1 : ℝ)^t.1)
        exact ⟨_, hE.mul hL⟩
      obtain ⟨Lsum, hLsum⟩ := exists_limit_finsetSum s
        (fun t n => ((-1 : ℝ)^t.1 * normalizedElementary a n t.1) * normalizedPowerSum a n t.2) hterms
      have hlead := (tendsto_normalizedElementary_of_derivative_consistent a ha p).const_mul
        ((-1 : ℝ)^(p + 1) * (p : ℝ))
      refine ⟨((-1 : ℝ)^(p + 1) * (p : ℝ) *
        ((-1 : ℝ)^p * derivativeCoefficients a p)) - Lsum, ?_⟩
      simpa only [s, ← normalizedPowerSum_newton a _ p hp] using hlead.sub hLsum

/-- Proposition 2.4: every deterministic derivative-consistent array satisfies the O-V conditions. -/
theorem hasOVLimit_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) : HasOVLimit a :=
  hasOVLimit_of_powerSumsConverge (powerSumsConverge_of_derivative_consistent a ha)

/-- A shared real-root polynomial representation also implies the O-V conditions. -/
theorem hasOVLimit_of_shared_infinityRowPolynomial (a : Draft.Array) (c : ℕ → ℝ)
    (hrows : ∀ n, rowPolynomial (a n) = infinityRowPolynomial c (n + 1)) : HasOVLimit a := by
  apply hasOVLimit_of_derivative_consistent a
  intro n
  exact (derivativeRow_eq_of_sharedCoefficients (n + 1) c (a (n + 1)) (a n)
    (hrows (n + 1)) (hrows n)).symm

end OrbitalBeta.Foundations
