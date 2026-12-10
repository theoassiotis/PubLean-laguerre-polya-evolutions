module

public import OrbitalBeta.Foundations.DixonAndersonDunklIntertwining
public import OrbitalBeta.Foundations.DunklEuler
public import LaguerreGeneral.Internal.EulerIntertwining

/-! The actual canonical real symmetric-polynomial link preserves each
homogeneous degree and evaluation at zero. Native Euler intertwining supplies
the former; actual interlacing support over the zero row supplies the latter. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft LaguerreGeneral LaguerreGeneral.Internal

/-- Over the reals the ordinary Euler eigen-equation characterizes homogeneous
polynomials coefficient by coefficient, including degree zero and empty types. -/
theorem isHomogeneous_of_polynomialEuler_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (n : ℕ) (h : polynomialEuler p = n • p) :
    p.IsHomogeneous n := by
  intro d hd
  have hc := congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) h
  rw [coeff_polynomialEuler, coeff_smul] at hc
  have hs : (∑ i : σ, (d i : ℝ)) = (n : ℝ) := by
    apply mul_right_cancel₀ hd
    simpa only [nsmul_eq_mul] using hc
  change Finsupp.weight (1 : σ → ℕ) d = n
  rw [Finsupp.weight_eq_sum]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast hs

/-- The native coordinate-update Euler expression agrees with the literal
ordinary polynomial Euler operator, at every real coordinate vector. -/
theorem b3Expr_eq_eval_polynomialEuler (N : ℕ) (p : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    b3Expr N (fun y => eval y p) x = eval x (polynomialEuler p) := by
  simp only [b3Expr, polynomialEuler, map_sum, map_mul, eval_X,
    partialExpr_polynomial_eval]

/-- Actual native Euler intertwining gives the correct Euler eigen-equation
for the actual canonical image, without imposing it on the chosen image. -/
theorem polynomialEuler_dixonAndersonPolynomialLinearMap (t : PositiveTheta) (N n : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) (hp : p.val.IsHomogeneous n) :
    polynomialEuler (dixonAndersonPolynomialLinearMap t N p).val =
      n • (dixonAndersonPolynomialLinearMap t N p).val := by
  let q := (dixonAndersonPolynomialLinearMap t N p).val
  apply polynomial_eq_of_eq_on_strictChamber (N+1)
  intro x hx
  have hleft : b3Expr (N+1) (fun y => eval y q) x =
      b3Expr (N+1) (dixonAndersonLinkExpr N t.val (fun y => eval y p.val)) x := by
    unfold b3Expr
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact partialExpr_congr_on_isOpen (N+1) i _ (isOpen_strictChamber (N+1)) _ _
      (fun z hz => (dixonAndersonPolynomialLinearMap_native_integral t N p z hz).symm) x hx
  have heuler (y : Fin N → ℝ) : b3Expr N (fun z => eval z p.val) y =
      (n : ℝ) * eval y p.val := by
    rw [b3Expr_eq_eval_polynomialEuler]
    change eval y (∑ i : Fin N, X i * pderiv i p.val) = _
    rw [hp.sum_X_mul_pderiv]
    simp [nsmul_eq_mul]
  calc
    _ = b3Expr (N+1) (fun y => eval y q) x :=
      (b3Expr_eq_eval_polynomialEuler (N+1) q x).symm
    _ = b3Expr (N+1) (dixonAndersonLinkExpr N t.val (fun y => eval y p.val)) x := hleft
    _ = dixonAndersonLinkExpr N t.val (b3Expr N (fun y => eval y p.val)) x :=
      b3_intertwining_symmetricPolynomial N t.val t.property p.val p.property x hx
    _ = (n : ℝ) * dixonAndersonLinkExpr N t.val (fun y => eval y p.val) x := by
      unfold dixonAndersonLinkExpr
      simp_rw [heuler]
      exact integral_const_mul _ _
    _ = _ := by
      rw [dixonAndersonPolynomialLinearMap_native_integral t N p x hx]
      simp [nsmul_eq_mul]

/-- The actual canonical link preserves homogeneous degree exactly. -/
theorem isHomogeneous_dixonAndersonPolynomialLinearMap (t : PositiveTheta) (N n : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) (hp : p.val.IsHomogeneous n) :
    (dixonAndersonPolynomialLinearMap t N p).val.IsHomogeneous n :=
  isHomogeneous_of_polynomialEuler_eq _ n
    (polynomialEuler_dixonAndersonPolynomialLinearMap t N n p hp)

/-- The actual probability kernel at a zero upper row is supported on the
zero lower row. This includes the empty row without a separate instance. -/
theorem actualWeightedRootKernel_zero_ae (θ : Theta) (N : ℕ) :
    ∀ᵐ a ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ
      (OrbitalBeta.constantRow (N+1) 0), a = OrbitalBeta.constantRow N 0 := by
  filter_upwards [weightedRootKernel_ae_interlaces N (OrbitalBeta.weightedRootExistence N) θ
    (OrbitalBeta.constantRow (N+1) 0)] with a ha
  apply Subtype.ext
  funext i
  exact le_antisymm (ha i).2 (ha i).1

/-- Evaluation at zero is preserved by the actual canonical polynomial link. -/
@[simp] theorem eval_zero_dixonAndersonPolynomialLinearMap (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) :
    eval (0 : Fin (N+1) → ℝ) (dixonAndersonPolynomialLinearMap t N p).val =
      eval (0 : Fin N → ℝ) p.val := by
  have h := dixonAndersonPolynomialLinearMap_integral t N p (OrbitalBeta.constantRow (N+1) 0)
  calc
    _ = ∫ a : Row N, eval a.val p.val
        ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t)
          (OrbitalBeta.constantRow (N+1) 0) := h.symm
    _ = ∫ _a : Row N, eval (0 : Fin N → ℝ) p.val
        ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t)
          (OrbitalBeta.constantRow (N+1) 0) := by
      apply integral_congr_ae
      filter_upwards [actualWeightedRootKernel_zero_ae (.finite t) N] with a ha
      rw [ha]
      rfl
    _ = _ := by simp

/-- Equivalent exact constant-coefficient preservation. -/
@[simp] theorem coeff_zero_dixonAndersonPolynomialLinearMap (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) :
    (dixonAndersonPolynomialLinearMap t N p).val.coeff 0 = p.val.coeff 0 := by
  simpa only [eval_zero, constantCoeff_eq] using eval_zero_dixonAndersonPolynomialLinearMap t N p

end OrbitalBeta.Foundations
