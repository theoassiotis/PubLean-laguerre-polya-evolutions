module

public import LaguerreGeneral.Internal.CollisionCancellation
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Rename

/-! Generic polynomial swap divided differences over an integral domain.
The denominator convention here is explicitly X_i-X_j. No paper parameter or
positive-theta sign convention is identified with this internal algebra. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations

variable {R σ τ : Type*} [CommRing R] [DecidableEq σ] [DecidableEq τ]

/-- Generalization of the pinned real finite-variable collision cancellation
proof: subtraction of a variable swap is divisible by the variable difference. -/
lemma X_sub_X_dvd_sub_rename_swap (i j : σ) (p : MvPolynomial σ R) :
    (X i-X j) ∣ p-rename (Equiv.swap i j) p := by
  have hX (k : σ) : (X i-X j : MvPolynomial σ R) ∣ X k-X (Equiv.swap i j k) := by
    by_cases hki : k = i
    · subst k
      rw [Equiv.swap_apply_left]
    · by_cases hkj : k = j
      · subst k
        rw [Equiv.swap_apply_right, show (X j-X i : MvPolynomial σ R) = -(X i-X j) by ring]
        exact dvd_neg.mpr dvd_rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
        exact dvd_zero _
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [rename_C, sub_self]
      exact dvd_zero _
  | add p q hp hq =>
      rw [map_add, show p+q-(rename (Equiv.swap i j) p+rename (Equiv.swap i j) q) =
        (p-rename (Equiv.swap i j) p)+(q-rename (Equiv.swap i j) q) by ring]
      exact dvd_add hp hq
  | mul_X p k hp =>
      rw [map_mul, rename_X]
      have he : p*X k-rename (Equiv.swap i j) p*X (Equiv.swap i j k) =
          (p-rename (Equiv.swap i j) p)*X k+
            rename (Equiv.swap i j) p*(X k-X (Equiv.swap i j k)) := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hX k) _)

variable [IsDomain R]

omit [DecidableEq σ] in
lemma X_sub_X_ne_zero {i j : σ} (hij : i ≠ j) : (X i-X j : MvPolynomial σ R) ≠ 0 :=
  sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)

/-- Existence and uniqueness precede the quotient construction. -/
lemma exists_unique_swapDividedDifference (i j : σ) (hij : i ≠ j) (p : MvPolynomial σ R) :
    ∃! q : MvPolynomial σ R, (X i-X j)*q = p-rename (Equiv.swap i j) p := by
  obtain ⟨q,hq⟩ := X_sub_X_dvd_sub_rename_swap i j p
  refine ⟨q,hq.symm,fun r hr => ?_⟩
  exact mul_left_cancel₀ (X_sub_X_ne_zero hij) (hr.trans hq)

/-- The unique polynomial quotient (p-swap_ij p)/(X_i-X_j), and zero when i=j. -/
def swapDividedDifference (i j : σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  if hij : i = j then 0 else Classical.choose (exists_unique_swapDividedDifference i j hij p)

@[simp] lemma swapDividedDifference_self (i : σ) (p : MvPolynomial σ R) :
    swapDividedDifference i i p = 0 := by simp [swapDividedDifference]

lemma mul_swapDividedDifference (i j : σ) (p : MvPolynomial σ R) :
    (X i-X j)*swapDividedDifference i j p = p-rename (Equiv.swap i j) p := by
  by_cases hij : i = j
  · subst j
    simp [Equiv.swap_self]
  · simp only [swapDividedDifference, dite_eq_right hij]
    exact (Classical.choose_spec (exists_unique_swapDividedDifference i j hij p)).1

lemma swapDividedDifference_unique {i j : σ} (hij : i ≠ j) (p q : MvPolynomial σ R)
    (hq : (X i-X j)*q = p-rename (Equiv.swap i j) p) :
    q = swapDividedDifference i j p := by
  exact mul_left_cancel₀ (X_sub_X_ne_zero hij) (hq.trans (mul_swapDividedDifference i j p).symm)

@[simp] lemma swapDividedDifference_zero (i j : σ) : swapDividedDifference i j (0 : MvPolynomial σ R) = 0 := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    simp

lemma swapDividedDifference_add (i j : σ) (p q : MvPolynomial σ R) :
    swapDividedDifference i j (p+q) = swapDividedDifference i j p+swapDividedDifference i j q := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    rw [mul_add, mul_swapDividedDifference, mul_swapDividedDifference, map_add]
    ring

lemma swapDividedDifference_C_mul (i j : σ) (c : R) (p : MvPolynomial σ R) :
    swapDividedDifference i j (C c*p) = C c*swapDividedDifference i j p := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    rw [map_mul, rename_C]
    calc
      _ = C c*((X i-X j)*swapDividedDifference i j p) := by ring
      _ = _ := by rw [mul_swapDividedDifference]; ring

/-- The constructed quotient is a literal R-linear operator on polynomials. -/
def swapDividedDifferenceLinear (i j : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun := swapDividedDifference i j
  map_add' := swapDividedDifference_add i j
  map_smul' c p := by
    simpa only [MvPolynomial.smul_eq_C_mul, RingHom.id_apply] using swapDividedDifference_C_mul i j c p

omit [IsDomain R] in
lemma rename_swap_involutive (i j : σ) (p : MvPolynomial σ R) :
    rename (Equiv.swap i j) (rename (Equiv.swap i j) p) = p := by
  rw [rename_rename]
  have he : ((Equiv.swap i j : σ → σ) ∘ Equiv.swap i j) = id :=
    funext (Equiv.swap_apply_self i j)
  rw [he, rename_id_apply]

/-- Reversing the two indices reverses the sign of the denominator. -/
lemma swapDividedDifference_antisymm (i j : σ) (p : MvPolynomial σ R) :
    swapDividedDifference j i p = -swapDividedDifference i j p := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique (Ne.symm hij)
    rw [← Equiv.swap_comm i j]
    calc
      (X j-X i)*(-swapDividedDifference i j p) = (X i-X j)*swapDividedDifference i j p := by ring
      _ = _ := mul_swapDividedDifference i j p

/-- The quotient itself is invariant under the defining swap. -/
lemma rename_swap_swapDividedDifference (i j : σ) (p : MvPolynomial σ R) :
    rename (Equiv.swap i j) (swapDividedDifference i j p) = swapDividedDifference i j p := by
  by_cases hij : i = j
  · subst j; simp
  · apply swapDividedDifference_unique hij
    have h := congrArg (rename (Equiv.swap i j)) (mul_swapDividedDifference i j p)
    simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
      rename_swap_involutive] at h
    calc
      _ = -((X j-X i)*rename (Equiv.swap i j) (swapDividedDifference i j p)) := by ring
      _ = _ := by rw [h]; ring

lemma swapDividedDifference_rename_swap (i j : σ) (p : MvPolynomial σ R) :
    swapDividedDifference i j (rename (Equiv.swap i j) p) = -swapDividedDifference i j p := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    rw [mul_neg, mul_swapDividedDifference, rename_swap_involutive]
    ring

@[simp] lemma swapDividedDifference_sq (i j : σ) (p : MvPolynomial σ R) :
    swapDividedDifference i j (swapDividedDifference i j p) = 0 := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    rw [rename_swap_swapDividedDifference, sub_self, mul_zero]

/-- The twisted Leibniz rule; ordinary multiplication is not preserved. -/
lemma swapDividedDifference_mul (i j : σ) (p q : MvPolynomial σ R) :
    swapDividedDifference i j (p*q) =
      swapDividedDifference i j p*q+rename (Equiv.swap i j) p*swapDividedDifference i j q := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    rw [map_mul]
    calc
      _ = ((X i-X j)*swapDividedDifference i j p)*q+
          rename (Equiv.swap i j) p*((X i-X j)*swapDividedDifference i j q) := by ring
      _ = _ := by rw [mul_swapDividedDifference, mul_swapDividedDifference]; ring

omit [IsDomain R] in
lemma rename_swap_covariance (e : σ ≃ τ) (i j : σ) (p : MvPolynomial σ R) :
    rename e (rename (Equiv.swap i j) p) = rename (Equiv.swap (e i) (e j)) (rename e p) := by
  simp only [rename_rename]
  rw [e.injective.swap_comp i j]

/-- Covariance under any bijective relabelling, not only permutations of Fin N. -/
lemma swapDividedDifference_rename (e : σ ≃ τ) (i j : σ) (p : MvPolynomial σ R) :
    rename e (swapDividedDifference i j p) =
      swapDividedDifference (e i) (e j) (rename e p) := by
  by_cases hij : i = j
  · subst j; simp
  · apply swapDividedDifference_unique (e.injective.ne hij)
    have h := congrArg (rename e) (mul_swapDividedDifference i j p)
    simpa only [map_mul, map_sub, rename_X, rename_swap_covariance] using h

@[simp] lemma swapDividedDifference_C (i j : σ) (c : R) :
    swapDividedDifference i j (C c) = 0 := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    simp

lemma swapDividedDifference_neg (i j : σ) (p : MvPolynomial σ R) :
    swapDividedDifference i j (-p) = -swapDividedDifference i j p :=
  (swapDividedDifferenceLinear i j).map_neg p

lemma swapDividedDifference_sub (i j : σ) (p q : MvPolynomial σ R) :
    swapDividedDifference i j (p-q) = swapDividedDifference i j p-swapDividedDifference i j q :=
  (swapDividedDifferenceLinear i j).map_sub p q

lemma swapDividedDifference_X {i j : σ} (hij : i ≠ j) (k : σ) :
    swapDividedDifference i j (X k : MvPolynomial σ R) =
      if k = i then 1 else if k = j then -1 else 0 := by
  symm
  apply swapDividedDifference_unique hij
  by_cases hki : k = i
  · subst k
    simp only [ite_true, mul_one, rename_X, Equiv.swap_apply_left]
  · by_cases hkj : k = j
    · subst k
      simp only [hki, ite_false, ite_true, rename_X, Equiv.swap_apply_right]
      ring
    · simp only [hki, hkj, ite_false, mul_zero, rename_X,
        Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]

lemma swapDividedDifference_eq_zero_of_swap_eq (i j : σ) (p : MvPolynomial σ R)
    (hp : rename (Equiv.swap i j) p = p) : swapDividedDifference i j p = 0 := by
  by_cases hij : i = j
  · subst j; simp
  · symm
    apply swapDividedDifference_unique hij
    rw [hp, sub_self, mul_zero]

end OrbitalBeta.Foundations
