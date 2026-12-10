module

public import OrbitalBeta.Foundations.DixonAndersonPolynomialLinearMap
public import OrbitalBeta.Foundations.NativeDunklLinkOperators
public import OrbitalBeta.Foundations.DunklSymmetricOperatorPreservation

/-! Actual canonical polynomial-link intertwining of the first power sum
and radial Dunkl operators. The native strict representation is supplied from
the actual all-weak-row polynomial link, with both reversals removed by proved
symmetry. No image or intertwining hypothesis is assumed in the final maps. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft MatrixBougerol LaguerreGeneral

/-- The canonical actual image supplies the native ascending strict-chamber
representation, rather than assuming it as an external input. -/
theorem dixonAndersonPolynomialLinearMap_native_integral (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ)
    (x : Fin (N+1) → ℝ) (hx : StrictMono x) :
    dixonAndersonLinkExpr N t.val (fun y => eval y p.val) x =
      eval x (dixonAndersonPolynomialLinearMap t N p).val := by
  let b : Row (N+1) := ⟨reverseCoordinates x,
    (hx.comp_strictAnti Fin.rev_strictAnti).antitone⟩
  have hb : StrictAnti b.val := hx.comp_strictAnti Fin.rev_strictAnti
  calc
    _ = ∫ a : Row N, eval a.val p.val
        ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b := by
      have h := integral_symmetricPolynomial_weightedRootKernel_strict_eq_native
        t N p.val p.property b hb
      simpa only [b, reverseCoordinates_involutive (N+1) x] using h.symm
    _ = eval b.val (dixonAndersonPolynomialLinearMap t N p).val :=
      dixonAndersonPolynomialLinearMap_integral t N p b
    _ = _ := eval_reverseCoordinates_of_isSymmetric _
      (dixonAndersonPolynomialLinearMap t N p).property x

/-- The actual power-sum operator restricted to native symmetric polynomials. -/
def symmetricDunklPowerSumOperator (κ : ℝ) (N k : ℕ) :
    Module.End ℝ (symmetricSubalgebra (Fin N) ℝ) where
  toFun p := ⟨dunklPowerSumOperator κ k p.val,
    dunklPowerSumOperator_preserves_isSymmetric κ k p.val p.property⟩
  map_add' p q := Subtype.ext ((dunklPowerSumOperator κ k).map_add p.val q.val)
  map_smul' c p := Subtype.ext ((dunklPowerSumOperator κ k).map_smul c p.val)

/-- The actual radial operator restricted to native symmetric polynomials. -/
def symmetricDunklRadialOperator (κ : ℝ) (N : ℕ) :
    Module.End ℝ (symmetricSubalgebra (Fin N) ℝ) where
  toFun p := ⟨dunklRadialOperator κ p.val,
    dunklRadialOperator_preserves_isSymmetric κ p.val p.property⟩
  map_add' p q := Subtype.ext ((dunklRadialOperator κ).map_add p.val q.val)
  map_smul' c p := Subtype.ext ((dunklRadialOperator κ).map_smul c p.val)

@[simp] theorem symmetricDunklPowerSumOperator_coe (κ : ℝ) (N k : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) :
    (symmetricDunklPowerSumOperator κ N k p).val = dunklPowerSumOperator κ k p.val := rfl

@[simp] theorem symmetricDunklRadialOperator_coe (κ : ℝ) (N : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) :
    (symmetricDunklRadialOperator κ N p).val = dunklRadialOperator κ p.val := rfl

/-- The first actual power-sum endomorphism is the literal sum of derivatives. -/
theorem dunklPowerSumOperator_one_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (κ : ℝ) (p : MvPolynomial σ ℝ) :
    dunklPowerSumOperator κ 1 p = ∑ i : σ, dunklPolynomial κ i p := by
  simp [dunklPowerSumOperator, LinearMap.sum_apply]

/-- The canonical actual polynomial link intertwines the first power sum.
All native image hypotheses are internally proved from the actual kernel. -/
theorem dixonAndersonPolynomialLinearMap_firstPowerSum (t : PositiveTheta) (N : ℕ) :
    (symmetricDunklPowerSumOperator t.val (N+1) 1).comp
        (dixonAndersonPolynomialLinearMap t N) =
      (dixonAndersonPolynomialLinearMap t N).comp (symmetricDunklPowerSumOperator t.val N 1) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  apply LaguerreGeneral.Internal.polynomial_eq_of_eq_on_strictChamber (N+1)
  intro x hx
  change eval x (dunklPowerSumOperator t.val 1 (dixonAndersonPolynomialLinearMap t N p).val) =
    eval x (dixonAndersonPolynomialLinearMap t N (symmetricDunklPowerSumOperator t.val N 1 p)).val
  rw [dunklPowerSumOperator_one_apply]
  calc
    _ = dixonAndersonLinkExpr N t.val
        (fun y => eval y (∑ i : Fin N, dunklPolynomial t.val i p.val)) x :=
      nativeLink_firstPowerSum N t.val t.property p.val p.property
        (dixonAndersonPolynomialLinearMap t N p).val
        (dixonAndersonPolynomialLinearMap t N p).property
        (dixonAndersonPolynomialLinearMap_native_integral t N p) x hx
    _ = _ := by
      rw [← dunklPowerSumOperator_one_apply]
      exact dixonAndersonPolynomialLinearMap_native_integral t N
        (symmetricDunklPowerSumOperator t.val N 1 p) x hx

/-- The canonical actual polynomial link intertwines the actual radial operator. -/
theorem dixonAndersonPolynomialLinearMap_radial (t : PositiveTheta) (N : ℕ) :
    (symmetricDunklRadialOperator t.val (N+1)).comp
        (dixonAndersonPolynomialLinearMap t N) =
      (dixonAndersonPolynomialLinearMap t N).comp (symmetricDunklRadialOperator t.val N) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  apply LaguerreGeneral.Internal.polynomial_eq_of_eq_on_strictChamber (N+1)
  intro x hx
  change eval x (dunklRadialOperator t.val (dixonAndersonPolynomialLinearMap t N p).val) =
    eval x (dixonAndersonPolynomialLinearMap t N (symmetricDunklRadialOperator t.val N p)).val
  exact (nativeLink_radial N t.val t.property p.val p.property
    (dixonAndersonPolynomialLinearMap t N p).val
    (dixonAndersonPolynomialLinearMap t N p).property
    (dixonAndersonPolynomialLinearMap_native_integral t N p) x hx).trans
      (dixonAndersonPolynomialLinearMap_native_integral t N
        (symmetricDunklRadialOperator t.val N p) x hx)

end OrbitalBeta.Foundations
