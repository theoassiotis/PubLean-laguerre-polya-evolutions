module
public import CauchyMoments.CauchyEigenvalueEnsemble
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# The actual secular-map Jacobian

For fixed distinct nodes `x`, the literal forward map sends prospective roots
`lam` to their trace difference and the residues of the secular polynomial.
The square coordinate convention places the trace difference at index zero
and each residue at the corresponding successor index. The pair/square
coordinate equivalence preserves actual product Lebesgue measure.

The actual forward map is smooth and its Frechet derivative is computed
explicitly. Its absolute determinant is `|Delta(lam) / Delta(x)|` for distinct
`lam`, in particular on a strictly interlacing chamber. The determinant proof
factors through deleted-root polynomial coefficients and an augmented
Vandermonde evaluation matrix. No change-of-variables or secular-bijection
premise is assumed. Global Hermitian spectral integration is separate.
-/

public section
noncomputable section
open Polynomial Matrix Finset
open scoped ContDiff
namespace CauchyMoments

@[expose] def secularDenominator {n : ℕ} (x : Fin n→ℝ) (i : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, (x i-x k)

theorem secularDenominator_ne_zero {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x) (i : Fin n) :
    secularDenominator x i≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hx h).symm)

@[expose] def secularForward {n : ℕ} (x : Fin n→ℝ) (_hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) : ℝ×(Fin n→ℝ) :=
  ((∑ j, lam j)-(∑ i, x i),
    fun i => -(∏ j, (x i-lam j))/secularDenominator x i)

@[expose] def secularForwardCoordinates {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) : Fin (n+1)→ℝ :=
  Fin.cons (secularForward x hx lam).1 (secularForward x hx lam).2

@[simp] theorem secularForwardCoordinates_zero {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) : secularForwardCoordinates x hx lam 0=(∑ j, lam j)-(∑ i, x i) := by
  rfl

@[simp] theorem secularForwardCoordinates_succ {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) (i : Fin n) :
    secularForwardCoordinates x hx lam i.succ=-(∏ j, (x i-lam j))/secularDenominator x i := by
  exact Fin.cons_succ _ _ i

@[expose] def secularDerivativeCLM {n : ℕ} (x : Fin n→ℝ) (lam : Fin (n+1)→ℝ) :
    (Fin (n+1)→ℝ)→L[ℝ] (Fin (n+1)→ℝ) :=
  ContinuousLinearMap.pi (Fin.cons (∑ j, ContinuousLinearMap.proj j)
    (fun i => ∑ j, ((∏ k ∈ Finset.univ.erase j, (x i-lam k))/secularDenominator x i) •
      ContinuousLinearMap.proj j))

@[expose] def secularDerivativeMatrix {n : ℕ} (x : Fin n→ℝ) (lam : Fin (n+1)→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun _ => 1)
    (fun i j => (∏ k ∈ Finset.univ.erase j, (x i-lam k))/secularDenominator x i))

theorem hasFDerivAt_secularForwardCoordinates {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) :
    HasFDerivAt (secularForwardCoordinates x hx) (secularDerivativeCLM x lam) lam := by
  apply hasFDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    have h := (HasFDerivAt.sum (u:=Finset.univ) (fun j _ =>
      (ContinuousLinearMap.proj j : (Fin (n+1)→ℝ)→L[ℝ] ℝ).hasFDerivAt (x:=lam))).sub_const (∑ i, x i)
    convert! h using 1
    · funext v
      simp only [secularForwardCoordinates_zero, Finset.sum_apply,
        ContinuousLinearMap.proj_apply]
  | succ i =>
    have h := (HasFDerivAt.finsetProd (u:=Finset.univ) (fun j _ =>
      ((ContinuousLinearMap.proj j : (Fin (n+1)→ℝ)→L[ℝ] ℝ).hasFDerivAt (x:=lam)).const_sub (x i))).neg.mul_const ((secularDenominator x i)⁻¹)
    convert! h using 1
    ext v
    simp only [Fin.cons_succ, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply,
      _root_.neg_apply, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, neg_neg]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv]
    ring

theorem secularDerivativeCLM_toMatrix {n : ℕ} (x : Fin n→ℝ) (lam : Fin (n+1)→ℝ) :
    LinearMap.toMatrix' (secularDerivativeCLM x lam).toLinearMap=secularDerivativeMatrix x lam := by
  ext i j
  cases i using Fin.cases with
  | zero => simp [LinearMap.toMatrix', secularDerivativeCLM, secularDerivativeMatrix]
  | succ i => simp [LinearMap.toMatrix', secularDerivativeCLM, secularDerivativeMatrix, Pi.single_apply]

@[expose] def secularCoordinateEquiv (n : ℕ) :
    (ℝ×(Fin n→ℝ))≃ₗ[ℝ] (Fin (n+1)→ℝ) where
  toFun y := Fin.cons y.1 y.2
  invFun f := (f 0,fun i => f i.succ)
  left_inv y := by cases y; rfl
  right_inv f := by funext i; cases i using Fin.cases <;> rfl
  map_add' y z := by funext i; cases i using Fin.cases <;> rfl
  map_smul' r y := by funext i; cases i using Fin.cases <;> rfl

theorem secularForwardCoordinates_eq_equiv {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) :
    secularForwardCoordinates x hx lam=secularCoordinateEquiv n (secularForward x hx lam) := by
  rfl

@[expose] def secularPairDerivativeCLM {n : ℕ} (x : Fin n→ℝ) (lam : Fin (n+1)→ℝ) :
    (Fin (n+1)→ℝ)→L[ℝ] (ℝ×(Fin n→ℝ)) :=
  (secularCoordinateEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (secularDerivativeCLM x lam)

theorem hasFDerivAt_secularForward {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) :
    HasFDerivAt (secularForward x hx) (secularPairDerivativeCLM x lam) lam := by
  have h := ((secularCoordinateEquiv n).symm.toContinuousLinearEquiv.hasFDerivAt
    (x:=secularForwardCoordinates x hx lam)).comp lam (hasFDerivAt_secularForwardCoordinates x hx lam)
  convert! h using 1

theorem volumePreserving_secularCoordinateEquiv (n : ℕ) :
    MeasureTheory.MeasurePreserving (secularCoordinateEquiv n) := by
  have h := MeasureTheory.MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  convert! h using 1
  funext y
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem contDiff_secularForwardCoordinates {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x) :
    ContDiff ℝ ∞ (secularForwardCoordinates x hx) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    change ContDiff ℝ ∞ (fun lam : Fin (n+1)→ℝ => (∑ j, lam j)-(∑ k, x k))
    fun_prop
  | succ i =>
    change ContDiff ℝ ∞ (fun lam : Fin (n+1)→ℝ => -(∏ j, (x i-lam j))/secularDenominator x i)
    fun_prop

theorem abs_prod_secularDenominator {n : ℕ} (v : Fin n→ℝ) :
    |∏ i, secularDenominator v i|=(eigenvalueVandermonde v)^2 := by
  have hp := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j : Fin n => |v i-v j|)
  have hset (i : Fin n) : ({i}ᶜ : Finset (Fin n))=Finset.univ.erase i := by
    ext j
    simp
  have hleft : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |v j-v i| * |v i-v j|) =
      (eigenvalueVandermonde v)^2 := by
    calc
      _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j-v i)^2 := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        rw [abs_sub_comm (v i) (v j), ←sq, sq_abs]
      _ = (eigenvalueVandermonde v)^2 := by
        simp_rw [Finset.prod_pow]
        rfl
  rw [hleft] at hp
  rw [hp, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [hset, secularDenominator, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact abs_sub_comm _ _

@[expose] def secularDeletedPolynomial {n : ℕ} (lam : Fin (n+1)→ℝ) (j : Fin (n+1)) : ℝ[X] :=
  ∏ k ∈ Finset.univ.erase j, (X-C (lam k))

@[expose] def secularCoefficientMatrix {n : ℕ} (lam : Fin (n+1)→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (fun k j => (secularDeletedPolynomial lam j).coeff k.val)

theorem natDegree_secularDeletedPolynomial {n : ℕ} (lam : Fin (n+1)→ℝ) (j : Fin (n+1)) :
    (secularDeletedPolynomial lam j).natDegree=n := by
  rw [secularDeletedPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  simp

theorem secularCoefficientMatrix_eval {n : ℕ} (lam : Fin (n+1)→ℝ) (t : ℝ) (j : Fin (n+1)) :
    (∑ k : Fin (n+1), t^k.val*secularCoefficientMatrix lam k j)=
      ∏ k ∈ Finset.univ.erase j, (t-lam k) := by
  have he := (secularDeletedPolynomial lam j).eval_eq_sum_range'
    (show (secularDeletedPolynomial lam j).natDegree<n+1 by
      rw [natDegree_secularDeletedPolynomial]; omega) t
  rw [←Fin.sum_univ_eq_sum_range] at he
  simp only [secularDeletedPolynomial, eval_prod, eval_sub, eval_X, eval_C] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  simp only [secularCoefficientMatrix, Matrix.of_apply, secularDeletedPolynomial]
  ring

theorem vandermonde_mul_secularCoefficientMatrix {n : ℕ} (lam : Fin (n+1)→ℝ) :
    Matrix.vandermonde lam*secularCoefficientMatrix lam=Matrix.diagonal (secularDenominator lam) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin (n+1), lam i^k.val*secularCoefficientMatrix lam k j)=_
  rw [secularCoefficientMatrix_eval]
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩, sub_self _⟩

theorem abs_det_secularCoefficientMatrix {n : ℕ} (lam : Fin (n+1)→ℝ)
    (hlam : Function.Injective lam) :
    |(secularCoefficientMatrix lam).det|=|eigenvalueVandermonde lam| := by
  have hdet := congrArg Matrix.det (vandermonde_mul_secularCoefficientMatrix lam)
  rw [Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_diagonal] at hdet
  change eigenvalueVandermonde lam*(secularCoefficientMatrix lam).det=∏ i, secularDenominator lam i at hdet
  have ha := congrArg abs hdet
  rw [abs_mul, abs_prod_secularDenominator] at ha
  have hne : |eigenvalueVandermonde lam|≠0 := by
    rw [abs_ne_zero]
    simpa only [eigenvalueVandermonde, Matrix.det_vandermonde] using Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  apply mul_left_cancel₀ hne
  rw [ha, ←sq_abs]
  ring

@[expose] def secularAugmentedEvaluationMatrix {n : ℕ} (x : Fin n→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun k => if k=Fin.last n then 1 else 0)
    (fun i k => (x i)^k.val))

theorem det_secularAugmentedEvaluationMatrix {n : ℕ} (x : Fin n→ℝ) :
    (secularAugmentedEvaluationMatrix x).det=(-1:ℝ)^n*eigenvalueVandermonde x := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
  · simp only [secularAugmentedEvaluationMatrix, Matrix.of_apply, Fin.cons_zero,
      ite_true, Fin.val_last, mul_one]
    congr 1
    calc
      _ = (Matrix.vandermonde x).det := by
        congr 1
        ext i j
        simp [Matrix.submatrix_apply, Fin.succAbove_last]
      _ = eigenvalueVandermonde x := by
        rw [Matrix.det_vandermonde]
        rfl
  · intro j _ hj
    simp [secularAugmentedEvaluationMatrix, hj]
  · simp

theorem abs_det_secularAugmentedEvaluationMatrix {n : ℕ} (x : Fin n→ℝ) :
    |(secularAugmentedEvaluationMatrix x).det|=|eigenvalueVandermonde x| := by
  rw [det_secularAugmentedEvaluationMatrix, abs_mul, abs_pow]
  norm_num

@[expose] def secularUnscaledDerivativeMatrix {n : ℕ} (x : Fin n→ℝ) (lam : Fin (n+1)→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun _ => 1)
    (fun i j => ∏ k ∈ Finset.univ.erase j, (x i-lam k)))

theorem secularAugmentedEvaluationMatrix_mul_coefficients {n : ℕ} (x : Fin n→ℝ)
    (lam : Fin (n+1)→ℝ) :
    secularAugmentedEvaluationMatrix x*secularCoefficientMatrix lam=
      secularUnscaledDerivativeMatrix x lam := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    rw [Matrix.mul_apply]
    simp only [secularAugmentedEvaluationMatrix, Matrix.of_apply, Fin.cons_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (secularDeletedPolynomial lam j).coeff n=1
    have hm := Polynomial.monic_prod_X_sub_C lam (Finset.univ.erase j)
    change (secularDeletedPolynomial lam j).Monic at hm
    simpa only [←coeff_natDegree, natDegree_secularDeletedPolynomial] using hm.leadingCoeff
  | succ i =>
    rw [Matrix.mul_apply]
    change (∑ k : Fin (n+1), x i^k.val*secularCoefficientMatrix lam k j)=_
    exact secularCoefficientMatrix_eval lam (x i) j

@[expose] def secularDenominatorScalingMatrix {n : ℕ} (x : Fin n→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.diagonal (Fin.cons 1 (fun i => (secularDenominator x i)⁻¹))

theorem secularDerivativeMatrix_factorization {n : ℕ} (x : Fin n→ℝ) (lam : Fin (n+1)→ℝ) :
    secularDerivativeMatrix x lam=secularDenominatorScalingMatrix x*
      (secularAugmentedEvaluationMatrix x*secularCoefficientMatrix lam) := by
  rw [secularAugmentedEvaluationMatrix_mul_coefficients]
  ext i j
  cases i using Fin.cases with
  | zero => simp [secularDerivativeMatrix, secularDenominatorScalingMatrix,
      secularUnscaledDerivativeMatrix, Matrix.diagonal_mul]
  | succ i => simp [secularDerivativeMatrix, secularDenominatorScalingMatrix,
      secularUnscaledDerivativeMatrix, Matrix.diagonal_mul, div_eq_mul_inv, mul_comm]

theorem abs_det_secularDenominatorScalingMatrix {n : ℕ} (x : Fin n→ℝ) :
    |(secularDenominatorScalingMatrix x).det|=((eigenvalueVandermonde x)^2)⁻¹ := by
  rw [secularDenominatorScalingMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
  rw [Finset.prod_inv_distrib, abs_inv, abs_prod_secularDenominator]

theorem abs_det_secularDerivativeMatrix {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) (hlam : Function.Injective lam) :
    |(secularDerivativeMatrix x lam).det|=|eigenvalueVandermonde lam/eigenvalueVandermonde x| := by
  rw [secularDerivativeMatrix_factorization, Matrix.det_mul, Matrix.det_mul,
    abs_mul, abs_mul, abs_det_secularDenominatorScalingMatrix,
    abs_det_secularAugmentedEvaluationMatrix, abs_det_secularCoefficientMatrix lam hlam]
  have hne : |eigenvalueVandermonde x|≠0 := by
    rw [abs_ne_zero]
    simpa only [eigenvalueVandermonde, Matrix.det_vandermonde] using
      Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [abs_div, ←sq_abs]
  field_simp

theorem abs_det_secularDerivativeCLM {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) (hlam : Function.Injective lam) :
    |(secularDerivativeCLM x lam).det|=|eigenvalueVandermonde lam/eigenvalueVandermonde x| := by
  change |LinearMap.det (secularDerivativeCLM x lam).toLinearMap|=_
  rw [←LinearMap.det_toMatrix', secularDerivativeCLM_toMatrix]
  exact abs_det_secularDerivativeMatrix x hx lam hlam

theorem abs_det_fderiv_secularForwardCoordinates {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x)
    (lam : Fin (n+1)→ℝ) (hlam : Function.Injective lam) :
    |(fderiv ℝ (secularForwardCoordinates x hx) lam).det|=
      |eigenvalueVandermonde lam/eigenvalueVandermonde x| := by
  rw [(hasFDerivAt_secularForwardCoordinates x hx lam).fderiv]
  exact abs_det_secularDerivativeCLM x hx lam hlam

end CauchyMoments
end
