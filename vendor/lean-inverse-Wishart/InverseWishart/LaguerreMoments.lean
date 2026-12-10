module

public import InverseWishart.FiniteKernelDraft
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Algebra.Polynomial.Monic

/-! Exact moments for the monic Laguerre polynomials used in (4.1).
The proof evaluates the Gamma integrals term by term and uses the
finite difference of a rising factorial. -/

@[expose] public section

open scoped BigOperators Polynomial
open MeasureTheory Set Finset

namespace InverseWishart

private noncomputable def rising (k : ℕ) (a : ℝ) : ℝ :=
  ∏ j ∈ range k, (a + (j : ℝ))

private theorem rising_succ_right (k : ℕ) (a : ℝ) :
    rising (k + 1) a = rising k a * (a + (k : ℝ)) := by
  simp only [rising, prod_range_succ]

private theorem rising_succ_left (k : ℕ) (a : ℝ) :
    rising (k + 1) a = a * rising k (a + 1) := by
  simp [rising, prod_range_succ', add_right_comm, add_assoc, mul_comm]

private theorem rising_sub_shift (k : ℕ) (a : ℝ) :
    rising (k + 1) a - rising (k + 1) (a + 1) =
      -((k : ℝ) + 1) * rising k (a + 1) := by
  rw [rising_succ_left, rising_succ_right]
  ring

private theorem gamma_nat_add (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + (k : ℝ)) = Real.Gamma a * rising k a := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (k : ℝ) ≠ 0),
      ih, rising_succ_right]
    ring

private noncomputable def alternating (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((-1 : ℝ)^j * f j)

private theorem alternating_succ (n : ℕ) (f : ℕ → ℝ) :
    alternating (n + 1) f = alternating n (fun j => f j - f (j + 1)) := by
  have h := Finset.sum_choose_succ_mul (fun j _ => (-1 : ℝ)^j * f j) n
  change alternating (n + 1) f =
    alternating n f + ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((-1 : ℝ)^(j + 1) * f (j + 1)) at h
  rw [h, alternating, alternating, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

private theorem alternating_const_mul (n : ℕ) (b : ℝ) (f : ℕ → ℝ) :
    alternating n (fun j => b * f j) = b * alternating n f := by
  simp only [alternating, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private theorem alternating_rising (n k : ℕ) (hkn : k ≤ n) (a : ℝ) :
    alternating n (fun j => rising k (a + (j : ℝ))) =
      if k = n then (-1 : ℝ)^n * (n.factorial : ℝ) else 0 := by
  induction n generalizing k a with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp [alternating, rising]
  | succ n ih =>
    cases k with
    | zero =>
      rw [alternating_succ]
      simp [alternating, rising]
    | succ k =>
      rw [alternating_succ]
      have he : (fun j : ℕ => rising (k + 1) (a + (j : ℝ)) -
          rising (k + 1) (a + ((j + 1 : ℕ) : ℝ))) =
          (fun j : ℕ => -((k : ℝ) + 1) * rising k ((a + 1) + (j : ℝ))) := by
        funext j
        rw [Nat.cast_succ, ← add_assoc, rising_sub_shift]
        rw [add_right_comm a (j : ℝ) 1]
      rw [he, alternating_const_mul, ih k (by omega) (a + 1)]
      by_cases h : k = n
      · subst k
        simp only [ite_true, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring
      · simp [h]

open Draft

private theorem positive_monomial_moment (ν : ℝ) (hν : -1 < ν) (k : ℕ) :
    Integrable (fun x : Positive => x.val ^ k * laguerreWeight ν x.val) positiveLebesgue ∧
    (∫ x : Positive, x.val ^ k * laguerreWeight ν x.val ∂positiveLebesgue) =
      Real.Gamma (ν + (k : ℝ) + 1) := by
  let f : ℝ → ℝ := fun x => x ^ k * laguerreWeight ν x
  have hpos : 0 < ν + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : EqOn (fun x : ℝ => Real.exp (-x) * x ^ ((ν + (k : ℝ) + 1) - 1)) f (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    change Real.exp (-x) * x ^ ((ν + (k : ℝ) + 1) - 1) = f x
    rw [show ν + (k : ℝ) + 1 - 1 = (k : ℝ) + ν by ring]
    rw [Real.rpow_add hx', Real.rpow_natCast]
    change Real.exp (-x) * (x ^ k * x ^ ν) = x ^ k * (x ^ ν * Real.exp (-x))
    ring
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hmap : positiveLebesgue.map (Subtype.val : Positive → ℝ) = volume.restrict (Ioi 0) :=
    map_comap_subtype_coe measurableSet_Ioi _
  constructor
  · apply (hm.integrable_map_iff (μ := positiveLebesgue) (g := f)).mp
    rw [hmap]
    exact (Real.GammaIntegral_convergent hpos).congr_fun he measurableSet_Ioi
  · change (∫ x : Positive, f x.val ∂positiveLebesgue) = _
    rw [← hm.integral_map, hmap, Real.Gamma_eq_integral hpos]
    exact setIntegral_congr_fun measurableSet_Ioi he.symm

private noncomputable def coefficient (ν : ℝ) (n j : ℕ) : ℝ :=
  ((-1 : ℝ)^n * Real.Gamma ((n : ℝ) + ν + 1)) *
    ((n.choose j : ℝ) * ((-1 : ℝ)^j / Real.Gamma ((j : ℝ) + ν + 1)))

private theorem monicLaguerre_eq_sum (ν : ℝ) (hν : -1 < ν) (n : ℕ) (x : ℝ) :
    monicLaguerre ν n x = ∑ j ∈ range (n + 1), coefficient ν n j * x ^ j := by
  rw [monicLaguerre, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hfac : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hga : Real.Gamma ((j : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hj' : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj : ((n - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - j)
  rw [coefficient, ← hfac]
  field_simp

/-- The coefficient formula with the common degree-dependent Gamma factor extracted. -/
theorem monicLaguerre_eq_choose_sum (ν : ℝ) (hν : -1 < ν) (n : ℕ) (x : ℝ) :
    monicLaguerre ν n x =
      ((-1 : ℝ)^n * Real.Gamma ((n : ℝ) + ν + 1)) *
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
          ((-1 : ℝ)^j / Real.Gamma ((j : ℝ) + ν + 1)) * x ^ j := by
  rw [monicLaguerre_eq_sum ν hν, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold coefficient
  ring

private theorem sign_square (n : ℕ) : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem coefficient_top (ν : ℝ) (hν : -1 < ν) (n : ℕ) : coefficient ν n n = 1 := by
  have hga : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  simp only [coefficient, Nat.choose_self, Nat.cast_one, one_mul]
  calc
    _ = ((-1 : ℝ)^n * (-1 : ℝ)^n) * (Real.Gamma ((n : ℝ) + ν + 1) /
        Real.Gamma ((n : ℝ) + ν + 1)) := by ring
    _ = 1 := by rw [sign_square, div_self hga, one_mul]

private theorem poly_monomial_moment (ν : ℝ) (hν : -1 < ν) (n k : ℕ) :
    Integrable (fun x : Positive =>
      monicLaguerre ν n x.val * x.val ^ k * laguerreWeight ν x.val) positiveLebesgue ∧
    (∫ x : Positive, monicLaguerre ν n x.val * x.val ^ k * laguerreWeight ν x.val
      ∂positiveLebesgue) =
      ((-1 : ℝ)^n * Real.Gamma ((n : ℝ) + ν + 1)) *
        alternating n (fun j => rising k ((ν + 1) + (j : ℝ))) := by
  have hfun : (fun x : Positive => monicLaguerre ν n x.val * x.val ^ k * laguerreWeight ν x.val) =
      (fun x : Positive => ∑ j ∈ range (n + 1),
        coefficient ν n j * (x.val ^ (j + k) * laguerreWeight ν x.val)) := by
    funext x
    rw [monicLaguerre_eq_sum ν hν, sum_mul, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  have hint (j : ℕ) (_ : j ∈ range (n + 1)) : Integrable
      (fun x : Positive => coefficient ν n j * (x.val ^ (j + k) * laguerreWeight ν x.val))
        positiveLebesgue :=
    (positive_monomial_moment ν hν (j + k)).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint, alternating, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul, (positive_monomial_moment ν hν (j + k)).2]
  let a : ℝ := ν + 1 + (j : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have he : ν + ((j + k : ℕ) : ℝ) + 1 = a + (k : ℝ) := by push_cast; dsimp [a]; ring
  have he' : (j : ℝ) + ν + 1 = a := by dsimp [a]; ring
  rw [he, gamma_nat_add k ha, coefficient, he']
  field_simp [(Real.Gamma_pos_of_pos ha).ne']
  ring

theorem laguerre_monomial_moment (ν : ℝ) (hν : -1 < ν) {n k : ℕ} (hk : k ≤ n) :
    Integrable (fun x : Positive =>
      monicLaguerre ν n x.val * x.val ^ k * laguerreWeight ν x.val) positiveLebesgue ∧
    (∫ x : Positive, monicLaguerre ν n x.val * x.val ^ k * laguerreWeight ν x.val
      ∂positiveLebesgue) =
      if k = n then laguerreNormSq ν n else 0 := by
  have h := poly_monomial_moment ν hν n k
  refine ⟨h.1, ?_⟩
  rw [h.2, alternating_rising n k hk]
  split_ifs with he
  · unfold laguerreNormSq
    calc
      _ = ((-1 : ℝ)^n * (-1 : ℝ)^n) *
        ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν + 1)) := by ring
      _ = _ := by rw [sign_square, one_mul]
  · simp

private theorem laguerre_orthogonal_of_le (ν : ℝ) (hν : -1 < ν) {n m : ℕ} (hm : m ≤ n) :
    Integrable (fun x : Positive =>
      monicLaguerre ν n x.val * monicLaguerre ν m x.val * laguerreWeight ν x.val) positiveLebesgue ∧
    (∫ x : Positive, monicLaguerre ν n x.val * monicLaguerre ν m x.val *
      laguerreWeight ν x.val ∂positiveLebesgue) = if n = m then laguerreNormSq ν n else 0 := by
  have hfun : (fun x : Positive =>
      monicLaguerre ν n x.val * monicLaguerre ν m x.val * laguerreWeight ν x.val) =
      (fun x : Positive => ∑ j ∈ range (m + 1),
        coefficient ν m j * (monicLaguerre ν n x.val * x.val ^ j * laguerreWeight ν x.val)) := by
    funext x
    rw [monicLaguerre_eq_sum ν hν m, mul_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  have hj (j : ℕ) (hj : j ∈ range (m + 1)) : j ≤ n := by
    exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans hm
  have hint (j : ℕ) (hj' : j ∈ range (m + 1)) : Integrable
      (fun x : Positive =>
        coefficient ν m j * (monicLaguerre ν n x.val * x.val ^ j * laguerreWeight ν x.val))
        positiveLebesgue := (laguerre_monomial_moment ν hν (hj j hj')).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  calc
    _ = ∑ j ∈ range (m + 1), coefficient ν m j *
        (if j = n then laguerreNormSq ν n else 0) := by
      apply sum_congr rfl
      intro j hj'
      rw [integral_const_mul, (laguerre_monomial_moment ν hν (hj j hj')).2]
    _ = _ := by
      by_cases hn : n = m
      · subst m
        rw [ite_eq_left rfl, sum_eq_single n]
        · simp [coefficient_top ν hν n]
        · intro j _ hne
          simp [hne]
        · simp
      · rw [ite_eq_right hn]
        apply sum_eq_zero
        intro j hj'
        have hjn : j ≠ n := by
          intro h
          subst j
          exact hn (le_antisymm (Nat.le_of_lt_succ (mem_range.mp hj')) hm)
        simp [hjn]

/-- Orthogonality and squared norms in Section 4 in the monic normalization. -/
theorem laguerreOrthogonality : LaguerreOrthogonality := by
  intro ν hν n m
  rcases le_total m n with h | h
  · exact laguerre_orthogonal_of_le ν hν h
  · have he : (fun x : Positive =>
        monicLaguerre ν n x.val * monicLaguerre ν m x.val * laguerreWeight ν x.val) =
        (fun x : Positive =>
          monicLaguerre ν m x.val * monicLaguerre ν n x.val * laguerreWeight ν x.val) := by
      funext x
      rw [mul_comm (monicLaguerre ν n x.val)]
    rw [he]
    obtain ⟨hi, heq⟩ := laguerre_orthogonal_of_le ν hν h
    refine ⟨hi, heq.trans ?_⟩
    by_cases e : n = m
    · subst m
      rfl
    · simp [e, Ne.symm e]

/-- Polynomial counterpart of the pointwise finite sum in Section 4. -/
@[no_expose] noncomputable def monicLaguerrePolynomial (ν : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), Polynomial.monomial j (coefficient ν n j)

theorem eval_monicLaguerrePolynomial (ν : ℝ) (hν : -1 < ν) (n : ℕ) (x : ℝ) :
    (monicLaguerrePolynomial ν n).eval x = monicLaguerre ν n x := by
  simp only [monicLaguerrePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    monicLaguerre_eq_sum ν hν n x]

theorem monicLaguerrePolynomial_degree (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    (monicLaguerrePolynomial ν n).natDegree = n ∧ (monicLaguerrePolynomial ν n).Monic := by
  have hc : (monicLaguerrePolynomial ν n).coeff n = 1 := by
    rw [monicLaguerrePolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial]
      simpa using coefficient_top ν hν n
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hj)
    · exact fun hn => (hn (mem_range.mpr (Nat.lt_succ_self n))).elim
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (n := n) (p := monicLaguerrePolynomial ν n)
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => by
      simp only [monicLaguerrePolynomial, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      exact Polynomial.coeff_monomial_of_ne _ (by have := mem_range.mp hi; omega)))
    (by rw [hc]; exact one_ne_zero)
  refine ⟨hd, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]

end InverseWishart
