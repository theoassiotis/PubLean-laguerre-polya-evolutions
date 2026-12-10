module

public import OrbitalBeta.Foundations.InfinityOV
public import OrbitalBeta.Foundations.BoundaryPowerSums

/-!
Normalized elementary symmetric limits for arbitrary O-V convergent arrays.
Newton's identities determine the limits from the O-V parameter alone.
-/
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

/-- The elementary symmetric limits recursively determined by the boundary power sums. -/
def canonicalElementary (ω : Omega) (p : ℕ) : ℝ :=
  match p with
  | 0 => 1
  | n + 1 => ((-1 : ℝ)^(n + 2) / ((n + 1 : ℕ) : ℝ)) *
      ∑ j : Fin (n + 1), ((-1 : ℝ)^(j : ℕ) * canonicalElementary ω j) *
        boundaryPowerSum ω (n + 1 - j)
termination_by p
decreasing_by exact j.is_lt

@[simp] theorem canonicalElementary_zero (ω : Omega) : canonicalElementary ω 0 = 1 := by
  rw [canonicalElementary]

theorem canonicalElementary_succ (ω : Omega) (n : ℕ) :
    canonicalElementary ω (n + 1) = ((-1 : ℝ)^(n + 2) / ((n + 1 : ℕ) : ℝ)) *
      ∑ j : Fin (n + 1), ((-1 : ℝ)^(j : ℕ) * canonicalElementary ω j) *
        boundaryPowerSum ω (n + 1 - j) := by
  rw [canonicalElementary]

private theorem sum_antidiagonal_filter_lt (F : ℕ → ℕ → ℝ) (p : ℕ) :
    (∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 < p), F t.1 t.2) =
      ∑ j : Fin p, F j (p - j) := by
  rw [Finset.sum_filter]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun t : ℕ × ℕ => if t.1 < p then F t.1 t.2 else 0) p]
  rw [Finset.sum_range_succ]
  simp only [lt_self_iff_false, ite_false, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => F j (p - j)) p]
  apply Finset.sum_congr rfl
  intro j hj
  exact ite_eq_left (Finset.mem_range.mp hj)

/-- Newton's identity solved for a normalized elementary statistic. -/
theorem normalizedElementary_newton (a : Draft.Array) (n p : ℕ) :
    (p : ℝ) * normalizedElementary a n p = (-1 : ℝ)^(p + 1) *
      ∑ j : Fin p, ((-1 : ℝ)^(j : ℕ) * normalizedElementary a n j) *
        normalizedPowerSum a n (p - j) := by
  have hraw := congrArg
    (MvPolynomial.aeval (fun i : Fin (n + 1) => (a n).val i / (n + 1 : ℕ)))
    (MvPolynomial.mul_esymm_eq_sum (Fin (n + 1)) ℝ p)
  have h : (p : ℝ) * normalizedElementary a n p = (-1 : ℝ)^(p + 1) *
      ∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 < p),
        ((-1 : ℝ)^t.1 * normalizedElementary a n t.1) * normalizedPowerSum a n t.2 := by
    simpa only [normalizedElementary, normalizedPowerSum, MvPolynomial.psum, map_mul,
      map_pow, map_neg, map_one, map_natCast, map_sum, MvPolynomial.aeval_X] using hraw
  rw [sum_antidiagonal_filter_lt
    (fun j k => ((-1 : ℝ)^j * normalizedElementary a n j) * normalizedPowerSum a n k) p] at h
  exact h

theorem normalizedElementary_eq_newton (a : Draft.Array) (n p : ℕ) (hp : 0 < p) :
    normalizedElementary a n p = ((-1 : ℝ)^(p + 1) / (p : ℝ)) *
      ∑ j : Fin p, ((-1 : ℝ)^(j : ℕ) * normalizedElementary a n j) *
        normalizedPowerSum a n (p - j) := by
  have h := normalizedElementary_newton a n p
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  calc
    normalizedElementary a n p =
        ((-1 : ℝ)^(p + 1) * ∑ j : Fin p,
          ((-1 : ℝ)^(j : ℕ) * normalizedElementary a n j) * normalizedPowerSum a n (p - j)) / (p : ℝ) :=
      (eq_div_iff hp0).mpr (by simpa only [mul_comm] using h)
    _ = _ := by ring

/-- Every normalized elementary statistic has a limit depending only on the O-V parameter. -/
theorem tendsto_normalizedElementary_of_ovLimit {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) (p : ℕ) :
    Tendsto (fun n => normalizedElementary a n p) atTop (𝓝 (canonicalElementary ω p)) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
      cases p with
      | zero =>
          simp only [normalizedElementary, MvPolynomial.esymm_zero, map_one, canonicalElementary_zero]
          exact tendsto_const_nhds
      | succ k =>
          have hsum : Tendsto (fun n => ∑ j : Fin (k + 1),
              ((-1 : ℝ)^(j : ℕ) * normalizedElementary a n j) * normalizedPowerSum a n (k + 1 - j))
              atTop (𝓝 (∑ j : Fin (k + 1),
                ((-1 : ℝ)^(j : ℕ) * canonicalElementary ω j) * boundaryPowerSum ω (k + 1 - j))) := by
            apply tendsto_finsetSum
            intro j _
            exact ((ih j j.is_lt).const_mul ((-1 : ℝ)^(j : ℕ))).mul
              (tendsto_normalizedPowerSum_of_ovLimit hω (by omega))
          have hlim := hsum.const_mul ((-1 : ℝ)^(k + 2) / ((k + 1 : ℕ) : ℝ))
          rw [canonicalElementary_succ]
          apply hlim.congr'
          exact Eventually.of_forall fun n =>
            (normalizedElementary_eq_newton a n (k + 1) (by omega)).symm

/-- Existential interface for coefficient-closure constructions. -/
theorem normalizedElementary_limits_of_ovLimit {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) :
    ∃ E : ℕ → ℝ, ∀ j, Tendsto (fun n => normalizedElementary a n j) atTop (𝓝 (E j)) :=
  ⟨canonicalElementary ω, tendsto_normalizedElementary_of_ovLimit hω⟩

/-- On derivative-consistent arrays this universal limit agrees with the shared coefficients. -/
theorem canonicalElementary_eq_derivativeCoefficients (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1))) {ω : Omega} (hω : OVLimit a ω)
    (p : ℕ) : canonicalElementary ω p = (-1 : ℝ)^p * derivativeCoefficients a p :=
  tendsto_nhds_unique (tendsto_normalizedElementary_of_ovLimit hω p)
    (tendsto_normalizedElementary_of_derivative_consistent a ha p)

/-- The universal elementary limits satisfy the inverse Newton recurrence as well. -/
theorem canonicalElementary_newton_powerSum (ω : Omega) (p : ℕ) (hp : 0 < p) :
    boundaryPowerSum ω p = ((-1 : ℝ)^(p + 1) * (p : ℝ)) * canonicalElementary ω p -
      ∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
        ((-1 : ℝ)^t.1 * canonicalElementary ω t.1) * boundaryPowerSum ω t.2 := by
  obtain ⟨a, hω⟩ := exists_ovLimit ω
  let s := (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p)
  have hsum : Tendsto (fun n => ∑ t ∈ s,
      ((-1 : ℝ)^t.1 * normalizedElementary a n t.1) * normalizedPowerSum a n t.2)
      atTop (𝓝 (∑ t ∈ s, ((-1 : ℝ)^t.1 * canonicalElementary ω t.1) * boundaryPowerSum ω t.2)) := by
    apply tendsto_finsetSum
    intro t ht
    have hmem := Finset.mem_filter.mp ht
    have htotal := Finset.mem_antidiagonal.mp hmem.1
    have ht2 : 0 < t.2 := by
      have := hmem.2.2
      omega
    exact ((tendsto_normalizedElementary_of_ovLimit hω t.1).const_mul ((-1 : ℝ)^t.1)).mul
      (tendsto_normalizedPowerSum_of_ovLimit hω ht2)
  have hlead := (tendsto_normalizedElementary_of_ovLimit hω p).const_mul
    ((-1 : ℝ)^(p + 1) * (p : ℝ))
  have hlim : Tendsto (fun n => normalizedPowerSum a n p) atTop
      (𝓝 (((-1 : ℝ)^(p + 1) * (p : ℝ)) * canonicalElementary ω p -
        ∑ t ∈ s, ((-1 : ℝ)^t.1 * canonicalElementary ω t.1) * boundaryPowerSum ω t.2)) := by
    simpa only [s, ← normalizedPowerSum_newton a _ p hp] using hlead.sub hsum
  exact tendsto_nhds_unique (tendsto_normalizedPowerSum_of_ovLimit hω hp) hlim

/-- Equality of all elementary limits implies equality of every positive boundary power sum. -/
theorem boundaryPowerSum_eq_of_canonicalElementary_eq (ω η : Omega)
    (hE : canonicalElementary ω = canonicalElementary η) :
    ∀ p : ℕ, 0 < p → boundaryPowerSum ω p = boundaryPowerSum η p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      have hA := canonicalElementary_newton_powerSum ω p hp
      have hB := canonicalElementary_newton_powerSum η p hp
      have hs : (∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
          ((-1 : ℝ)^t.1 * canonicalElementary ω t.1) * boundaryPowerSum ω t.2) =
        ∑ t ∈ (Finset.antidiagonal p).filter (fun t => t.1 ∈ Set.Ioo 0 p),
          ((-1 : ℝ)^t.1 * canonicalElementary η t.1) * boundaryPowerSum η t.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        have hmem := Finset.mem_filter.mp ht
        have htotal := Finset.mem_antidiagonal.mp hmem.1
        have htlt : t.2 < p := by have := hmem.2.1; omega
        have htpos : 0 < t.2 := by have := hmem.2.2; omega
        rw [hE, ih t.2 htlt htpos]
      rw [hs, hE] at hA
      exact hA.trans hB.symm

/-- The universal sequence of elementary limits determines the entire boundary parameter. -/
theorem canonicalElementary_injective : Function.Injective canonicalElementary := by
  intro ω η hE
  exact boundaryPowerSums_injective ω η (boundaryPowerSum_eq_of_canonicalElementary_eq ω η hE)

/-- Shared row coefficients are the actual bottom-constant coefficients of the array. -/
theorem derivativeCoefficients_eq_of_shared_infinityRowPolynomial (a : Draft.Array) (c : ℕ → ℝ)
    (hc0 : c 0 = 1)
    (hrows : ∀ n, rowPolynomial (a n) = infinityRowPolynomial c (n + 1)) :
    derivativeCoefficients a = c := by
  funext p
  cases p with
  | zero => rw [derivativeCoefficients_zero, hc0]
  | succ j =>
      change (rowPolynomial (a j)).coeff 0 / (Nat.factorial (j + 1) : ℝ) = c (j + 1)
      rw [hrows j]
      have hcoeff := coeff_infinityRowPolynomial_rev c (j + 1) (j + 1) (by omega) le_rfl
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at hcoeff
      rw [hcoeff]
      exact mul_div_cancel_right₀ _ (by positivity)

/-- A real-root array with the universal canonical row coefficients has the prescribed O-V limit. -/
theorem ovLimit_of_shared_canonicalElementary (a : Draft.Array) (ω : Omega)
    (hrows : ∀ n, rowPolynomial (a n) =
      infinityRowPolynomial (fun j => (-1 : ℝ)^j * canonicalElementary ω j) (n + 1)) :
    OVLimit a ω := by
  let c : ℕ → ℝ := fun j => (-1 : ℝ)^j * canonicalElementary ω j
  have hc0 : c 0 = 1 := by simp [c]
  have ha : ∀ n, a n = derivativeRow (n + 1) (a (n + 1)) := by
    intro n
    exact (derivativeRow_eq_of_sharedCoefficients (n + 1) c (a (n + 1)) (a n)
      (hrows (n + 1)) (hrows n)).symm
  obtain ⟨η, hη⟩ := hasOVLimit_of_derivative_consistent a ha
  have hdc := derivativeCoefficients_eq_of_shared_infinityRowPolynomial a c hc0 hrows
  have hE : canonicalElementary η = canonicalElementary ω := by
    funext p
    rw [canonicalElementary_eq_derivativeCoefficients a ha hη p, hdc]
    change (-1 : ℝ)^p * ((-1 : ℝ)^p * canonicalElementary ω p) = canonicalElementary ω p
    rw [← mul_assoc, ← mul_pow]
    simp
  have hηω := canonicalElementary_injective hE
  simpa only [hηω] using hη

end OrbitalBeta.Foundations
