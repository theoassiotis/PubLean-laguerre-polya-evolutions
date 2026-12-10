import ISDE.Approximation.WeakDeterminant
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The Vandermonde eigenfunction used to transform the independent
diffusions of (76)–(77) into the system of Proposition 3.7 in
arXiv:2408.00717v2. This module concerns the differential expressions. -/

open Finset
open scoped BigOperators ContDiff Matrix

namespace ISDE.Finite

open ISDE.Approximation

/-- The formal scalar generator (77) before the Vandermonde transform. -/
noncomputable def scalarGenerator (η : ℝ) (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x^2 / 2) * iteratedDeriv 2 f x + ((1-η/2-(N : ℝ))*x+1/2) * iteratedDeriv 1 f x

/-- Sum of the independent formal generators acting in the coordinate slots. -/
noncomputable def independentGenerator (η : ℝ) {N : ℕ}
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i, scalarGenerator η N (fun y => f (Function.update x i y)) (x i)

/-- The eigenvalue of the Vandermonde for the sum of the independent generators. -/
noncomputable def vandermondeEigenvalue (η : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ)-1) * (1-3*η/2-2*(N : ℝ)) / 6

theorem scalarGenerator_const_mul (η : ℝ) (N : ℕ) (a : ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    scalarGenerator η N (fun y => a*f y) x = a * scalarGenerator η N f x := by
  simp only [scalarGenerator, iteratedDeriv_const_mul_field]
  ring

theorem scalarGenerator_sum {ι : Type*} (η : ℝ) (N : ℕ) (s : Finset ι)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    scalarGenerator η N (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, scalarGenerator η N (f i) x := by
  have h₁ (i : ι) (hi : i ∈ s) : ContDiffAt ℝ 1 (f i) x := (h i hi).contDiffAt.of_le (by simp)
  have h₂ (i : ι) (hi : i ∈ s) : ContDiffAt ℝ 2 (f i) x := (h i hi).contDiffAt.of_le (by simp)
  have hd₁ := iteratedDeriv_fun_sum (n := 1) (I := s) h₁
  have hd₂ := iteratedDeriv_fun_sum (n := 2) (I := s) h₂
  unfold scalarGenerator
  rw [hd₁, hd₂, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

private noncomputable def evalMatrix {N : ℕ} (p : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j => p j (x i))

private noncomputable def otherFactors {N : ℕ} (p : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (j : Fin N) : ℝ :=
  ∏ k ∈ univ.erase j, p k (x (σ k))

private theorem det_evalMatrix_slice {N : ℕ} (p : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    (fun y => (evalMatrix p (Function.update x i y)).det) =
      fun y => ∑ σ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * otherFactors p x σ (σ.symm i)) * p (σ.symm i) y := by
  funext y
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ hσ
  let j := σ.symm i
  have hres : (∏ k ∈ univ.erase j, evalMatrix p (Function.update x i y) (σ k) k) =
      otherFactors p x σ j := by
    apply Finset.prod_congr rfl
    intro k hk
    have hn : σ k ≠ i := fun e => Finset.ne_of_mem_erase hk (σ.eq_symm_apply.mpr e)
    simp only [evalMatrix, Matrix.of_apply, Function.update_of_ne hn]
  rw [← Finset.prod_erase_mul univ _ (mem_univ j), hres]
  simp only [j, evalMatrix, Matrix.of_apply, Equiv.apply_symm_apply, Function.update_self, mul_assoc]

private theorem det_evalMatrix_updateCol {N : ℕ} (p : Fin N → ℝ → ℝ) (x q : Fin N → ℝ)
    (j : Fin N) :
    ((evalMatrix p x).updateCol j q).det =
      ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℝ) * otherFactors p x σ j) * q (σ j) := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ hσ
  have hres : (∏ k ∈ univ.erase j, ((evalMatrix p x).updateCol j q) (σ k) k) =
      otherFactors p x σ j := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]
    rfl
  rw [← Finset.prod_erase_mul univ _ (mem_univ j), hres, Matrix.updateCol_self, mul_assoc]

private theorem independentGenerator_evalDet (η : ℝ) {N : ℕ} (p : Fin N → ℝ → ℝ)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (x : Fin N → ℝ) :
    independentGenerator η (fun y => (evalMatrix p y).det) x =
      ∑ j, ((evalMatrix p x).updateCol j (fun i => scalarGenerator η N (p j) (x i))).det := by
  let T (σ : Equiv.Perm (Fin N)) (j : Fin N) :=
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * otherFactors p x σ j) * scalarGenerator η N (p j) (x (σ j))
  have he (i : Fin N) :
      scalarGenerator η N (fun y => (evalMatrix p (Function.update x i y)).det) (x i) =
        ∑ σ : Equiv.Perm (Fin N), T σ (σ.symm i) := by
    rw [det_evalMatrix_slice, scalarGenerator_sum]
    · apply Finset.sum_congr rfl
      intro σ hσ
      rw [scalarGenerator_const_mul]
      simp only [T, Equiv.apply_symm_apply]
    · intro σ hσ
      exact contDiff_const.mul (hp (σ.symm i))
  have hd (j : Fin N) :
      ((evalMatrix p x).updateCol j (fun i => scalarGenerator η N (p j) (x i))).det =
        ∑ σ, T σ j :=
    det_evalMatrix_updateCol p x _ j
  unfold independentGenerator
  simp_rw [he, hd]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (univ : Finset (Fin N)))]
  exact Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ.symm (T σ)

/-- The highest-degree coefficient of the scalar generator on the degree-`j` monomial. -/
noncomputable def monomialRate (η : ℝ) (N j : ℕ) : ℝ :=
  (j : ℝ) * (((j : ℝ)-1)/2 + 1-η/2-(N : ℝ))

private theorem scalarGenerator_monomial (η : ℝ) (N j : ℕ) (x : ℝ) :
    scalarGenerator η N (fun t => t ^ j) x =
      monomialRate η N j * x ^ j + ((j : ℝ)/2) * x ^ (j-1) := by
  simp only [scalarGenerator, iteratedDeriv_pow, monomialRate]
  rcases j with _ | _ | j
  · simp
  · norm_num [Nat.descFactorial_succ]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_mul]
    have hj₁ : j + 1 + 1 - 1 = j+1 := by omega
    have hj₂ : j + 1 + 1 - 2 = j := by omega
    simp only [hj₁, hj₂, Nat.cast_succ, pow_succ]
    ring

private theorem scalarGenerator_negMonomial (η : ℝ) (N j : ℕ) (x : ℝ) :
    scalarGenerator η N (fun t => (-t) ^ j) x =
      monomialRate η N j * (-x) ^ j - ((j : ℝ)/2) * (-x) ^ (j-1) := by
  have he : (fun t : ℝ => (-t)^j) = fun t => (-1 : ℝ)^j * t^j := by
    funext t
    rw [← mul_pow, neg_one_mul]
  rw [he, scalarGenerator_const_mul, scalarGenerator_monomial]
  cases j with
  | zero => simp
  | succ j =>
    rw [show (-x)^(j+1) = (-1 : ℝ)^(j+1) * x^(j+1) by rw [← mul_pow, neg_one_mul],
      show (-x)^((j+1)-1) = (-1 : ℝ)^j * x^j by simp only [Nat.add_sub_cancel]; rw [← mul_pow, neg_one_mul],
      Nat.add_sub_cancel, pow_succ (-1 : ℝ)]
    ring

/-- The sum of the scalar rates up to degree `r-1`. -/
theorem sum_monomialRate (η : ℝ) (N r : ℕ) :
    (∑ j ∈ range r, monomialRate η N j) =
      (r : ℝ) * ((r : ℝ)-1) * (2*(r : ℝ)+2-3*η-6*(N : ℝ)) / 12 := by
  induction r with
  | zero => simp
  | succ r hr =>
    rw [Finset.sum_range_succ, hr]
    simp only [monomialRate, Nat.cast_succ]
    ring

/-- At rank `N`, the scalar monomial rates sum to the Vandermonde eigenvalue. -/
theorem sum_monomialRate_fin (η : ℝ) (N : ℕ) :
    (∑ j : Fin N, monomialRate η N j.val) = vandermondeEigenvalue η N := by
  rw [Fin.sum_univ_eq_sum_range, sum_monomialRate]
  unfold vandermondeEigenvalue
  ring

/-- The eigenfunction identity for the exact coefficients of (77).
It is an equality of differential expressions on the whole coordinate space. -/
theorem independentGenerator_descendingVandermonde (η : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    independentGenerator η descendingVandermonde x =
      vandermondeEigenvalue η N * descendingVandermonde x := by
  let p (j : Fin N) (t : ℝ) := (-t)^j.val
  let M := evalMatrix p x
  have hV : (descendingVandermonde : (Fin N → ℝ) → ℝ) = fun y => (evalMatrix p y).det := by
    funext y
    rfl
  rw [hV, independentGenerator_evalDet η p (fun j => contDiff_id.neg.pow j.val)]
  have hj (j : Fin N) : (M.updateCol j (fun i => scalarGenerator η N (p j) (x i))).det =
      monomialRate η N j * M.det := by
    by_cases hz : j.val = 0
    · have hc : (fun i => scalarGenerator η N (p j) (x i)) =
          monomialRate η N j • (fun i => M i j) := by
        funext i
        dsimp only [p, M]
        rw [scalarGenerator_negMonomial]
        simp [hz, evalMatrix, Pi.smul_apply, smul_eq_mul]
      rw [hc, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    · let k : Fin N := ⟨j.val-1, by have ht := j.isLt; omega⟩
      have hk : k ≠ j := by
        intro he
        have := congrArg Fin.val he
        change j.val-1 = j.val at this
        omega
      have hc : (fun i => scalarGenerator η N (p j) (x i)) =
          monomialRate η N j • (fun i => M i j) +
            (-(j.val : ℝ)/2) • (fun i => M i k) := by
        funext i
        dsimp only [p, M]
        rw [scalarGenerator_negMonomial]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalMatrix, Matrix.of_apply, k]
        ring
      rw [hc, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self,
        Matrix.det_updateCol_smul, Matrix.det_updateCol_eq_zero hk, mul_zero, add_zero]
  change (∑ j, (M.updateCol j (fun i => scalarGenerator η N (p j) (x i))).det) =
    vandermondeEigenvalue η N * M.det
  simp_rw [hj, ← Finset.sum_mul]
  rw [sum_monomialRate_fin]

end ISDE.Finite
