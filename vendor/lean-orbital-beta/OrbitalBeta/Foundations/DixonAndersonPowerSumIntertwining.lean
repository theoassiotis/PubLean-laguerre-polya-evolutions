module

public import OrbitalBeta.Foundations.DixonAndersonDunklIntertwining
public import OrbitalBeta.Foundations.PowerSumIntertwiningInduction

/-! The actual finite-positive Dixon--Anderson polynomial link intertwines
ALL positive Dunkl power sums. The genuine restricted commutator and the proved
first-order/radial base identities supply every input to induction. The false
rank-changing index-zero relation is neither assumed nor asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
namespace OrbitalBeta.Foundations
open Draft

/-- The actual power-sum/radial commutator descends to the proved symmetric
invariant subspace, including index zero as a commutator identity only. -/
theorem symmetricDunklPowerSumOperator_radial_commutator
    (κ : ℝ) (hκ : 0 ≤ κ) (N k : ℕ) :
    (symmetricDunklPowerSumOperator κ N k).comp (symmetricDunklRadialOperator κ N) -
        (symmetricDunklRadialOperator κ N).comp (symmetricDunklPowerSumOperator κ N k) =
      (k : ℝ) • symmetricDunklPowerSumOperator κ N (k+1) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change dunklPowerSumOperator κ k (dunklRadialOperator κ p.val) -
      dunklRadialOperator κ (dunklPowerSumOperator κ k p.val) =
        (k : ℝ) • dunklPowerSumOperator κ (k+1) p.val
  rw [dunklPowerSumOperator_radial κ hκ k p.val]
  abel

/-- The actual canonical polynomial link intertwines every POSITIVE power
sum. There is deliberately no zero-index statement across changing ranks. -/
theorem dixonAndersonPolynomialLinearMap_powerSum (t : PositiveTheta) (N k : ℕ)
    (hk : 0 < k) :
    (symmetricDunklPowerSumOperator t.val (N+1) k).comp
        (dixonAndersonPolynomialLinearMap t N) =
      (dixonAndersonPolynomialLinearMap t N).comp (symmetricDunklPowerSumOperator t.val N k) := by
  exact intertwining_all_positive_of_powerSum_commutators
    (dixonAndersonPolynomialLinearMap t N)
    (symmetricDunklPowerSumOperator t.val (N+1))
    (symmetricDunklPowerSumOperator t.val N)
    (symmetricDunklRadialOperator t.val (N+1))
    (symmetricDunklRadialOperator t.val N)
    (fun r _ => symmetricDunklPowerSumOperator_radial_commutator t.val t.property.le (N+1) r)
    (fun r _ => symmetricDunklPowerSumOperator_radial_commutator t.val t.property.le N r)
    (dixonAndersonPolynomialLinearMap_firstPowerSum t N)
    (dixonAndersonPolynomialLinearMap_radial t N) k hk

theorem dixonAndersonPolynomialLinearMap_powerSum_apply (t : PositiveTheta) (N k : ℕ)
    (hk : 0 < k) (p : symmetricSubalgebra (Fin N) ℝ) :
    symmetricDunklPowerSumOperator t.val (N+1) k (dixonAndersonPolynomialLinearMap t N p) =
      dixonAndersonPolynomialLinearMap t N (symmetricDunklPowerSumOperator t.val N k p) :=
  congrArg (fun F => F p) (dixonAndersonPolynomialLinearMap_powerSum t N k hk)

/-- The exact actual ALL-weak-row integral identity for every positive
power-sum operator; every polynomial moment is genuinely integrable. -/
theorem integral_powerSum_actualWeightedRootKernel (t : PositiveTheta) (N k : ℕ)
    (hk : 0 < k) (p : symmetricSubalgebra (Fin N) ℝ) (b : Row (N+1)) :
    (∫ a : Row N, eval a.val (dunklPowerSumOperator t.val k p.val)
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
      eval b.val (dunklPowerSumOperator t.val k (dixonAndersonPolynomialLinearMap t N p).val) := by
  have h := congrArg
    (fun q : symmetricSubalgebra (Fin (N+1)) ℝ => eval b.val q.val)
    (dixonAndersonPolynomialLinearMap_powerSum_apply t N k hk p)
  exact (dixonAndersonPolynomialLinearMap_integral t N
    (symmetricDunklPowerSumOperator t.val N k p) b).trans h.symm

/-- Source-facing actual DA kernel specialization, with ties and signed
upper rows included and every positive power k allowed. -/
theorem integral_powerSum_dixonAnderson (t : PositiveTheta) (n k : ℕ)
    (hk : 0 < k) (p : symmetricSubalgebra (Fin (n+1)) ℝ) (b : Row (n+2)) :
    (∫ a : Row (n+1), eval a.val (dunklPowerSumOperator t.val k p.val)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      eval b.val (dunklPowerSumOperator t.val k (dixonAndersonPolynomialLinearMap t (n+1) p).val) :=
  integral_powerSum_actualWeightedRootKernel t (n+1) k hk p b

end OrbitalBeta.Foundations
