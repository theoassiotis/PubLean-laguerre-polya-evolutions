module

public import HuaPickrell.Definitions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! The polynomial Vandermonde eigenfunction in Lemma 4.1. The lower degree terms
have repeated columns in the alternating determinant. -/

public section

open scoped BigOperators

namespace HuaPickrell

variable {n : ℕ}

theorem vandermonde_eq_det (x : Fin n → ℝ) :
    vandermonde x = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  unfold vandermonde
  apply Finset.prod_congr rfl
  intro i _
  rw [show Finset.univ.filter (i < ·) = Finset.Ioi i by ext j; simp]

theorem vandermonde_pos_of_strictMono {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < vandermonde x := by
  unfold vandermonde
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  exact sub_pos.mpr (hx (Finset.mem_filter.mp hj).2)

private theorem det_rowExpansion (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private theorem sum_det_updateRows_eq_cols (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, (A.updateRow i (B i)).det) =
      ∑ j, (A.updateCol j (fun i => B i j)).det := by
  simp_rw [det_rowExpansion]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A.updateCol j (fun r => B r j) i (σ i))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp σ (fun j =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A.updateCol j (fun r => B r j) i (σ i))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    rw [Matrix.updateRow_self, Matrix.updateCol_self]
  · rw [Matrix.updateRow_ne hk, Matrix.updateCol_ne (σ.injective.ne hk)]

private theorem hasDerivAt_deriv_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => t ^ m)) (deriv (deriv (fun t : ℝ => t ^ m)) x) x := by
  have heq : deriv (fun t : ℝ => t ^ m) = fun t => (m : ℝ) * t ^ (m - 1) :=
    funext fun y => (hasDerivAt_pow m y).deriv
  rw [heq]
  exact ((hasDerivAt_pow (m - 1) x).const_mul (m : ℝ)).differentiableAt.hasDerivAt

private theorem vandermonde_differential_row (c₂ c₁ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    c₂ * deriv (deriv (fun t => vandermonde (Function.update x i t))) (x i) +
      c₁ * deriv (fun t => vandermonde (Function.update x i t)) (x i) =
      ((Matrix.vandermonde x).updateRow i (fun j =>
        c₂ * deriv (deriv (fun t => t ^ j.val)) (x i) +
        c₁ * deriv (fun t => t ^ j.val) (x i))).det := by
  let A := Matrix.vandermonde x
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.detRowAlternating.toMultilinearMap.toLinearMap A i)
  let r (t : ℝ) (j : Fin n) := t ^ j.val
  let r₁ (t : ℝ) (j : Fin n) := deriv (fun u => u ^ j.val) t
  let r₂ (t : ℝ) (j : Fin n) := deriv (deriv (fun u => u ^ j.val)) t
  have hr₁ (t : ℝ) : HasDerivAt r (r₁ t) t := hasDerivAt_pi.mpr fun j =>
    (hasDerivAt_pow j.val t).differentiableAt.hasDerivAt
  have hr₂ (t : ℝ) : HasDerivAt r₁ (r₂ t) t := hasDerivAt_pi.mpr fun j =>
    hasDerivAt_deriv_pow j.val t
  have hfun : (fun t => vandermonde (Function.update x i t)) = fun t => L (r t) := by
    funext t
    rw [vandermonde_eq_det]
    change (Matrix.vandermonde (Function.update x i t)).det = (A.updateRow i (r t)).det
    congr 1
    ext k j
    by_cases hk : k = i
    · subst k
      simp [A, r, Matrix.vandermonde_apply, Matrix.updateRow_self]
    · simp [A, r, Matrix.vandermonde_apply, Matrix.updateRow_ne hk, Function.update_of_ne hk]
  have h₁ : deriv (fun t => L (r t)) = fun t => L (r₁ t) :=
    funext fun t => (L.hasFDerivAt.comp_hasDerivAt t (hr₁ t)).deriv
  have h₂ : deriv (fun t => L (r₁ t)) (x i) = L (r₂ (x i)) :=
    (L.hasFDerivAt.comp_hasDerivAt (x i) (hr₂ (x i))).deriv
  rw [hfun, h₁, h₂]
  change c₂ * L (r₂ (x i)) + c₁ * L (r₁ (x i)) =
    L (fun j => c₂ * r₂ (x i) j + c₁ * r₁ (x i) j)
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  rfl

private theorem generator_vandermonde_row (s : ℂ) (x : Fin n → ℝ) (i : Fin n) :
    generator s n (fun t => vandermonde (Function.update x i t)) (x i) =
      ((Matrix.vandermonde x).updateRow i
        (fun j => generator s n (fun t => t ^ j.val) (x i))).det :=
  vandermonde_differential_row (a (x i)) (drift s n (x i)) x i

private theorem second_deriv_monomial (k : ℕ) (x : ℝ) :
    deriv (deriv (fun t : ℝ => t ^ k)) x = (k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) := by
  have h₁ : deriv (fun t : ℝ => t ^ k) = fun t => (k : ℝ) * t ^ (k - 1) :=
    funext fun y => (hasDerivAt_pow k y).deriv
  rw [h₁, ((hasDerivAt_pow (k - 1) x).const_mul (k : ℝ)).deriv]
  obtain _ | k := k
  · simp
  · rw [show k + 1 - 2 = k - 1 by omega]
    simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
    ring

private noncomputable def monomialLeading (β : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) + β * (k : ℝ)

private theorem generator_monomial (s : ℂ) (n k : ℕ) (x : ℝ) :
    generator s n (fun t => t ^ k) x =
      monomialLeading (2 - 2 * (n : ℝ) - 2 * s.re) k * x ^ k +
        (2 * s.im * (k : ℝ)) * x ^ (k - 1) +
        ((k : ℝ) * ((k : ℝ) - 1)) * x ^ (k - 2) := by
  have h₁ : deriv (fun t : ℝ => t ^ k) = fun t => (k : ℝ) * t ^ (k - 1) :=
    funext fun y => (hasDerivAt_pow k y).deriv
  rw [generator, second_deriv_monomial, h₁]
  obtain _ | _ | k := k
  · simp [monomialLeading]
  · simp [monomialLeading, drift]
  · simp [monomialLeading, a, drift, pow_add]
    ring

private theorem sum_monomialLeading (β : ℝ) (n : ℕ) :
    (∑ j : Fin n, monomialLeading β j.val) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 4 + 3 * β) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin n, monomialLeading β j.val) + monomialLeading β n = _
    rw [ih]
    simp only [Nat.cast_succ, monomialLeading]
    ring

/-- The diagonal eigenvalues on monomials sum to the Vandermonde eigenvalue. -/
theorem sum_monomialGenerator_diagonal (s : ℂ) (n : ℕ) :
    (∑ j : Fin n, ((j.val : ℝ) * ((j.val : ℝ) - 1) +
      (2 - 2 * (n : ℝ) - 2 * s.re) * (j.val : ℝ))) = eigenvalue s n := by
  change (∑ j : Fin n, monomialLeading (2 - 2 * (n : ℝ) - 2 * s.re) j.val) = _
  rw [sum_monomialLeading, eigenvalue]
  ring

private theorem det_lowerPower_column (x : Fin n → ℝ) (j : Fin n) (d : ℕ) (hd : 0 < d)
    (c : ℝ) (hc : j.val < d → c = 0) :
    ((Matrix.vandermonde x).updateCol j (fun i => c * x i ^ (j.val - d))).det = 0 := by
  let A := Matrix.vandermonde x
  have heq : (fun i => c * x i ^ (j.val - d)) = c • (fun i => x i ^ (j.val - d)) := rfl
  rw [heq, Matrix.det_updateCol_smul]
  by_cases h : j.val < d
  · rw [hc h, zero_mul]
  · let k : Fin n := ⟨j.val - d, by omega⟩
    have hkj : k ≠ j := by
      intro he
      have hh : j.val - d = j.val := congrArg Fin.val he
      omega
    have hcol : (fun i => x i ^ (j.val - d)) = fun i => A i k := rfl
    rw [hcol, Matrix.det_updateCol_eq_zero hkj, mul_zero]

private theorem det_generator_column (s : ℂ) (x : Fin n → ℝ) (j : Fin n) :
    ((Matrix.vandermonde x).updateCol j
      (fun i => generator s n (fun t => t ^ j.val) (x i))).det =
        monomialLeading (2 - 2 * (n : ℝ) - 2 * s.re) j.val * (Matrix.vandermonde x).det := by
  let A := Matrix.vandermonde x
  let c := monomialLeading (2 - 2 * (n : ℝ) - 2 * s.re) j.val
  have hcol : (fun i => generator s n (fun t => t ^ j.val) (x i)) =
      (c • (fun i => A i j)) + (fun i => (2 * s.im * (j.val : ℝ)) * x i ^ (j.val - 1)) +
        (fun i => ((j.val : ℝ) * ((j.val : ℝ) - 1)) * x i ^ (j.val - 2)) :=
    funext fun i => generator_monomial s n j.val (x i)
  have hc₁ : j.val < 1 → (2 * s.im * (j.val : ℝ)) = 0 := by
    intro hj
    have : j.val = 0 := by omega
    simp [this]
  have hc₂ : j.val < 2 → ((j.val : ℝ) * ((j.val : ℝ) - 1)) = 0 := by
    intro hj
    interval_cases h : j.val <;> simp
  rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
    Matrix.updateCol_eq_self, det_lowerPower_column x j 1 Nat.zero_lt_one _ hc₁,
    det_lowerPower_column x j 2 (by norm_num) _ hc₂, add_zero, add_zero]

/-- The Vandermonde is harmonic for the additive coordinate Laplacian. -/
theorem laplacian_vandermonde (x : Fin n → ℝ) :
    (∑ i, deriv (deriv (fun t => vandermonde (Function.update x i t))) (x i)) = 0 := by
  let A := Matrix.vandermonde x
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    deriv (deriv (fun t => t ^ j.val)) (x i)
  calc
    _ = ∑ i, (A.updateRow i (B i)).det := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [one_mul, zero_mul, add_zero] using vandermonde_differential_row 1 0 x i
    _ = ∑ j, (A.updateCol j (fun i => B i j)).det := sum_det_updateRows_eq_cols A B
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp only [A, B, second_deriv_monomial]
      apply det_lowerPower_column x j 2 (by decide)
      intro hj
      interval_cases h : j.val <;> simp

/-- The sum of the independent scalar generators acts on the Vandermonde with
the eigenvalue given in Lemma 4.1. -/
theorem generator_vandermonde (s : ℂ) (x : Fin n → ℝ) :
    (∑ i, generator s n (fun t => vandermonde (Function.update x i t)) (x i)) =
      eigenvalue s n * vandermonde x := by
  rw [vandermonde_eq_det]
  let A := Matrix.vandermonde x
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => generator s n (fun t => t ^ j.val) (x i)
  calc
    _ = ∑ i, (A.updateRow i (B i)).det :=
      Finset.sum_congr rfl fun i _ => generator_vandermonde_row s x i
    _ = ∑ j, (A.updateCol j (fun i => B i j)).det := sum_det_updateRows_eq_cols A B
    _ = (∑ j : Fin n, monomialLeading (2 - 2 * (n : ℝ) - 2 * s.re) j.val) * A.det := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => det_generator_column s x j
    _ = _ := by
      rw [sum_monomialLeading, eigenvalue]
      ring

end HuaPickrell
