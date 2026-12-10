module

public import InverseWishart.ProjectionMarginal
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Product-space integrability and algebra for finite Gram kernels. -/

@[expose] public section

open scoped BigOperators Classical
open Equiv MeasureTheory

namespace InverseWishart

noncomputable def gramKernel {X ι : Type*} [Fintype ι] (ψ : ι → X → ℝ)
    (x y : X) : ℝ :=
  ∑ i, ψ i x * ψ i y

private noncomputable def evalMatrix {X ι : Type*} {n : ℕ}
    (ψ : ι → X → ℝ) (x : Fin n → X) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun i j => ψ j (x i)

private theorem matrix_gramKernel {X ι : Type*} [Fintype ι] {n : ℕ}
    (ψ : ι → X → ℝ) (x : Fin n → X) :
    (Matrix.of (fun i j : Fin n => gramKernel ψ (x i) (x j))) =
      evalMatrix ψ x * (evalMatrix ψ x).transpose := by
  ext i j
  simp [gramKernel, Matrix.mul_apply, evalMatrix]

theorem kernelDet_gram_nonneg {X ι : Type*} [Fintype ι] {n : ℕ}
    (ψ : ι → X → ℝ) (x : Fin n → X) : 0 ≤ kernelDet (gramKernel ψ) x := by
  rw [kernelDet, matrix_gramKernel]
  simpa using (Matrix.posSemidef_self_mul_conjTranspose (evalMatrix ψ x)).det_nonneg

theorem kernelDet_gram_eq_zero_of_card_lt {X ι : Type*} [Fintype ι] {n : ℕ}
    (ψ : ι → X → ℝ) (x : Fin n → X) (h : Fintype.card ι < n) :
    kernelDet (gramKernel ψ) x = 0 := by
  let A := evalMatrix ψ x
  rw [kernelDet, matrix_gramKernel]
  by_contra hd
  have hr := Matrix.rank_of_det_ne_zero hd
  have hb : (A * A.transpose).rank ≤ Fintype.card ι :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  rw [hr, Fintype.card_fin] at hb
  omega

theorem kernelDet_eq_zero_of_not_injective {X : Type*} {n : ℕ}
    (K : X → X → ℝ) (x : Fin n → X) (h : ¬Function.Injective x) :
    kernelDet K x = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, not_imp, exists_prop] using h
  unfold kernelDet
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp only [Matrix.of_apply, hij]

theorem kernelDet_permute {X : Type*} {n : ℕ}
    (K : X → X → ℝ) (x : Fin n → X) (σ : Perm (Fin n)) :
    kernelDet K (x ∘ σ) = kernelDet K x := by
  let A := Matrix.of fun i j : Fin n => K (x i) (x j)
  change (A.submatrix σ σ).det = A.det
  exact Matrix.det_submatrix_equiv_self σ A

theorem integrable_kernelDet_gram {X ι : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (ψ : ι → X → ℝ)
    (hψ : ∀ i j, Integrable (fun x => ψ i x * ψ j x) μ) (n : ℕ) :
    Integrable (kernelDet (n := n) (gramKernel ψ)) (Measure.pi fun _ : Fin n => μ) := by
  have hsum (x : Fin n → X) : kernelDet (gramKernel ψ) x =
      ∑ σ : Perm (Fin n), ∑ β : Fin n → ι,
        ((Perm.sign σ : ℤ) : ℝ) * ∏ j, ψ (β (σ.symm j)) (x j) * ψ (β j) (x j) := by
    rw [kernelDet, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.of_apply, gramKernel, Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    calc
      _ = ∏ i, ψ (β (σ.symm (σ i))) (x (σ i)) := by simp
      _ = _ := Equiv.prod_comp σ (fun j => ψ (β (σ.symm j)) (x j))
  rw [show kernelDet (n := n) (gramKernel ψ) = _ from funext hsum]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun β _ =>
    (Integrable.fintype_prod (fun j => hψ (β (σ.symm j)) (β j))).const_mul _

end InverseWishart
