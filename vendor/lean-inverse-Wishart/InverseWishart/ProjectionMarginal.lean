module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Ring

/-! One-coordinate integration for the determinant of a finite projection kernel. -/

@[expose] public section

open scoped BigOperators Classical
open Equiv MeasureTheory

namespace InverseWishart

noncomputable def kernelDet {X : Type*} {n : ℕ} (K : X → X → ℝ) (x : Fin n → X) : ℝ :=
  (Matrix.of fun i j : Fin n => K (x i) (x j)).det

private noncomputable def kernelTerm {X : Type*} {n : ℕ} (K : X → X → ℝ)
    (σ : Perm (Fin n)) (x : Fin n → X) : ℝ :=
  ∏ i, K (x (σ i)) (x i)

private theorem kernelTerm_cons_zero {X : Type*} {n : ℕ} (K : X → X → ℝ)
    (σ : Perm (Fin n)) (x : Fin n → X) (z : X) :
    kernelTerm K (Perm.decomposeFin.symm (0, σ)) (Fin.cons z x) =
      K z z * kernelTerm K σ x := by
  simp only [kernelTerm, Fin.prod_univ_succ, Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero,
    Fin.cons_succ]

private theorem kernelTerm_cons_succ {X : Type*} {n : ℕ} (K : X → X → ℝ)
    (σ : Perm (Fin n)) (x : Fin n → X) (j : Fin n) (z : X) :
    kernelTerm K (Perm.decomposeFin.symm (j.succ, σ)) (Fin.cons z x) =
      (K (x j) z * K z (x (σ.symm j))) *
        ∏ i ∈ Finset.univ.erase (σ.symm j), K (x (σ i)) (x i) := by
  let t := σ.symm j
  have ht : σ t = j := σ.apply_symm_apply j
  rw [kernelTerm, Fin.prod_univ_succ]
  simp only [Perm.decomposeFin_symm_apply_zero, Fin.cons_zero, Fin.cons_succ,
    Perm.decomposeFin_symm_apply_succ]
  let f : Fin n → ℝ := fun i =>
    K (Fin.cons (α := fun _ => X) z x (swap 0 j.succ (σ i).succ)) (x i)
  change K (x j) z * ∏ i, f i = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  have hf : f t = K z (x t) := by simp [f, ht]
  rw [hf, ← mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hit := (Finset.mem_erase.mp hi).1
  have hσ : (σ i).succ ≠ j.succ := by
    intro hij
    exact hit (σ.injective ((Fin.succ_inj.mp hij).trans ht.symm))
  simp [f, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hσ]

private theorem kernelTerm_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : X → X → ℝ) (d : ℝ)
    (hdiag : Integrable (fun z => K z z) μ ∧ (∫ z, K z z ∂μ) = d)
    (hproj : ∀ a b, Integrable (fun z => K a z * K z b) μ ∧
      (∫ z, K a z * K z b ∂μ) = K a b)
    {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → X) (p : Fin (n + 1)) :
    Integrable (fun z => kernelTerm K (Perm.decomposeFin.symm (p, σ)) (Fin.cons z x)) μ ∧
      (∫ z, kernelTerm K (Perm.decomposeFin.symm (p, σ)) (Fin.cons z x) ∂μ) =
        (if p = 0 then d else 1) * kernelTerm K σ x := by
  refine Fin.cases ?_ (fun j => ?_) p
  · simp only [kernelTerm_cons_zero, ite_true, integral_mul_const, hdiag.2]
    exact ⟨hdiag.1.mul_const _, trivial⟩
  · let t := σ.symm j
    have ht : σ t = j := σ.apply_symm_apply j
    have he : kernelTerm K σ x =
        K (x j) (x t) * ∏ i ∈ Finset.univ.erase t, K (x (σ i)) (x i) := by
      rw [kernelTerm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ht]
    simp only [kernelTerm_cons_succ, Fin.succ_ne_zero, ite_false, one_mul,
      integral_mul_const, he]
    exact ⟨(hproj (x j) (x t)).1.mul_const _, congrArg (fun v => v * _) (hproj (x j) (x t)).2⟩

/-- Integrating one coordinate of a projection determinant produces the factor d − n. -/
theorem kernelDet_integral_cons {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : X → X → ℝ) (d : ℝ)
    (hdiag : Integrable (fun z => K z z) μ ∧ (∫ z, K z z ∂μ) = d)
    (hproj : ∀ a b, Integrable (fun z => K a z * K z b) μ ∧
      (∫ z, K a z * K z b ∂μ) = K a b)
    {n : ℕ} (x : Fin n → X) :
    Integrable (fun z => kernelDet K (Fin.cons z x)) μ ∧
      (∫ z, kernelDet K (Fin.cons z x) ∂μ) = (d - (n : ℝ)) * kernelDet K x := by
  have hsum (z : X) : kernelDet K (Fin.cons z x) =
      ∑ p : Fin (n + 1), ∑ σ : Perm (Fin n),
        ((Perm.sign (Perm.decomposeFin.symm (p, σ)) : ℤ) : ℝ) *
          kernelTerm K (Perm.decomposeFin.symm (p, σ)) (Fin.cons z x) := by
    rw [kernelDet, Matrix.det_apply', ← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    simp only [kernelTerm, Matrix.of_apply]
  have hint (p : Fin (n + 1)) (σ : Perm (Fin n)) : Integrable (fun z =>
      ((Perm.sign (Perm.decomposeFin.symm (p, σ)) : ℤ) : ℝ) *
        kernelTerm K (Perm.decomposeFin.symm (p, σ)) (Fin.cons z x)) μ :=
    (kernelTerm_integral K d hdiag hproj σ x p).1.const_mul _
  constructor
  · simp only [hsum]
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun σ _ => hint p σ
  · simp only [hsum]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun σ _ => hint p σ]
    simp_rw [integral_finsetSum _ fun σ _ => hint _ σ, integral_const_mul,
      (kernelTerm_integral K d hdiag hproj _ x _).2, Perm.decomposeFin.symm_sign]
    rw [Fin.sum_univ_succ]
    simp only [ite_true, ite_false, Fin.succ_ne_zero, one_mul, Units.val_neg, Int.cast_neg, neg_one_mul]
    simp_rw [show (∀ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) * (d * kernelTerm K σ x) =
      d * (((Perm.sign σ : ℤ) : ℝ) * kernelTerm K σ x)) from fun σ => by ring, ← Finset.mul_sum]
    rw [kernelDet, Matrix.det_apply']
    simp only [kernelTerm, Matrix.of_apply]
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end InverseWishart
