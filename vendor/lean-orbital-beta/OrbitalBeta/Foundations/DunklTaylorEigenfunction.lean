module

public import OrbitalBeta.Foundations.DunklTaylorAnalytic
public import OrbitalBeta.Foundations.DunklPolynomialEvaluation
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The actual entire polynomial Taylor sum satisfies the joint Dunkl
eigenfunction equation at points where the reflection quotients are
defined. Noncollision is explicit; no removable-singularity theorem or
orbital/Bessel representation is assumed. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The summable actual Jacobian series may be evaluated on a coordinate
unit vector. Its sum is the corresponding ordinary derivative of the
actual Taylor sum. -/
theorem hasSum_dunklHomogeneousTaylor_pderiv
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) (i : σ) :
    HasSum (fun n => aeval z (pderiv i (dunklHomogeneousTaylor κ hκ a n)))
      (fderiv ℂ (dunklTaylorSum κ hκ a) z (Pi.single i 1)) := by
  let ev : ((σ → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)
  have h := ev.hasSum (summable_dunklTaylorDifferential κ hκ a z).hasSum
  change HasSum (fun n =>
    complexPolynomialDifferential (dunklHomogeneousTaylor κ hκ a n) z (Pi.single i 1))
    (dunklTaylorDifferential κ hκ a z (Pi.single i 1)) at h
  rw [← fderiv_dunklTaylorSum] at h
  convert h using 1
  funext n
  symm
  simp [complexPolynomialDifferential_apply, Pi.single_apply]

/-- Both reflected Taylor series converge, so subtraction and division
by the fixed coordinate difference commute with their sum. This series
identity itself also holds when that scalar is zero; the operator
identification below separately requires noncollision. -/
theorem hasSum_dunklHomogeneousTaylor_reflectionQuotient
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) (i j : σ) :
    HasSum (fun n =>
      (dunklHomogeneousTaylorEval κ hκ a n z-
        dunklHomogeneousTaylorEval κ hκ a n (fun k => z (Equiv.swap i j k)))/(z i-z j))
      ((dunklTaylorSum κ hκ a z-
        dunklTaylorSum κ hκ a (fun k => z (Equiv.swap i j k)))/(z i-z j)) := by
  exact ((summable_dunklHomogeneousTaylorEval κ hκ a z).hasSum.sub
    (summable_dunklHomogeneousTaylorEval κ hκ a (fun k => z (Equiv.swap i j k))).hasSum).div_const _

theorem aeval_dunklPolynomial_dunklHomogeneousTaylor_succ
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) (i : σ) (n : ℕ) :
    aeval z (dunklPolynomial κ i (dunklHomogeneousTaylor κ hκ a (n+1))) =
      (a i : ℂ)*dunklHomogeneousTaylorEval κ hκ a n z := by
  rw [dunklPolynomial_dunklHomogeneousTaylor, MvPolynomial.smul_eq_C_mul,
    map_mul, aeval_C]
  rfl

/-- Summing the actual algebraic recurrence gives the joint eigenvalue
times the actual Taylor sum. The degree-zero derivative vanishes. -/
theorem tsum_aeval_dunklPolynomial_dunklHomogeneousTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) (i : σ) :
    (∑' n, aeval z (dunklPolynomial κ i (dunklHomogeneousTaylor κ hκ a n))) =
      (a i : ℂ)*dunklTaylorSum κ hκ a z := by
  let f : ℕ → ℂ := fun n => aeval z (dunklPolynomial κ i (dunklHomogeneousTaylor κ hκ a n))
  have hsucc (n : ℕ) : f (n+1) = (a i : ℂ)*dunklHomogeneousTaylorEval κ hκ a n z :=
    aeval_dunklPolynomial_dunklHomogeneousTaylor_succ κ hκ a z i n
  have hs : Summable (fun n => f (n+1)) :=
    ((summable_dunklHomogeneousTaylorEval κ hκ a z).mul_left (a i : ℂ)).congr
      (fun n => (hsucc n).symm)
  have hzero : f 0 = 0 := by
    dsimp only [f]
    rw [dunklHomogeneousTaylor_zero]
    change aeval z (dunklPolynomial κ i (C 1)) = 0
    rw [dunklPolynomial_C, map_zero]
  change (∑' n, f n) = _
  rw [tsum_eq_zero_add' hs, hzero, zero_add]
  calc
    (∑' n, f (n+1)) = ∑' n, (a i : ℂ)*dunklHomogeneousTaylorEval κ hκ a n z :=
      tsum_congr hsucc
    _ = (a i : ℂ)*dunklTaylorSum κ hκ a z := by rw [tsum_mul_left]; rfl

/-- The actual entire Taylor sum is a joint eigenfunction of the
off-diagonal complex Dunkl expression at every point regular for i.
The collision exclusion is an explicit hypothesis. -/
theorem dunklOffDiagonal_dunklTaylorSum
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) (i : σ)
    (hregular : ∀ j, j ≠ i → z i ≠ z j) :
    dunklOffDiagonal κ i (dunklTaylorSum κ hκ a) z =
      (a i : ℂ)*dunklTaylorSum κ hκ a z := by
  have hquot := hasSum_sum (s := Finset.univ.erase i)
    (fun j _ => hasSum_dunklHomogeneousTaylor_reflectionQuotient κ hκ a z i j)
  have hseries := (hasSum_dunklHomogeneousTaylor_pderiv κ hκ a z i).add
    (hquot.mul_left (κ : ℂ))
  change HasSum (fun n =>
    aeval z (pderiv i (dunklHomogeneousTaylor κ hκ a n))+(κ : ℂ)*
      ∑ j ∈ Finset.univ.erase i,
        (dunklHomogeneousTaylorEval κ hκ a n z-
          dunklHomogeneousTaylorEval κ hκ a n (fun k => z (Equiv.swap i j k)))/(z i-z j))
    (dunklOffDiagonal κ i (dunklTaylorSum κ hκ a) z) at hseries
  have hactual : HasSum
      (fun n => aeval z (dunklPolynomial κ i (dunklHomogeneousTaylor κ hκ a n)))
      (dunklOffDiagonal κ i (dunklTaylorSum κ hκ a) z) := by
    convert hseries using 1
    funext n
    symm
    have hpoly :=
      dunklOffDiagonal_complexPolynomial κ i (dunklHomogeneousTaylor κ hκ a n) z hregular
    rw [dunklOffDiagonal, fderiv_complexPolynomial_single] at hpoly
    exact hpoly
  exact hactual.tsum_eq.symm.trans
    (tsum_aeval_dunklPolynomial_dunklHomogeneousTaylor κ hκ a z i)

end OrbitalBeta.Foundations
