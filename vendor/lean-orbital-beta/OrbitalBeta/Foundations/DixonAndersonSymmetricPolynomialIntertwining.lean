module

public import OrbitalBeta.Foundations.DixonAndersonPowerSumIntertwining
public import OrbitalBeta.Foundations.SymmetricOperatorIntertwining
public import OrbitalBeta.Foundations.SymmetricPowerSumStability

/-! The actual finite-positive Dixon--Anderson polynomial link intertwines
all native symmetric polynomial Dunkl operators. The lower-rank operator is
the genuine specialization setting the final spectral variable to zero. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
namespace OrbitalBeta.Foundations
open Draft

/-- Polynomial Dunkl action restricted to the actual invariant symmetric
polynomial space. This is not an action on arbitrary raw functions. -/
def symmetricDunklPolynomialAction (κ : ℝ) (σ : Type*) [Fintype σ] [DecidableEq σ] :
    symmetricSubalgebra σ ℝ →ₐ[ℝ] Module.End ℝ (symmetricSubalgebra σ ℝ) where
  toFun p :=
    { toFun := fun q => ⟨dunklAction κ p.val q.val,
        dunklAction_preserves_isSymmetric κ p.val q.val p.property q.property⟩
      map_add' := fun q r => Subtype.ext ((dunklAction κ p.val).map_add q.val r.val)
      map_smul' := fun c q => Subtype.ext ((dunklAction κ p.val).map_smul c q.val) }
  map_zero' := by
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    change dunklAction κ 0 q.val = 0
    simp
  map_one' := by
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    change dunklAction κ 1 q.val = q.val
    simp
  map_add' p q := by
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change dunklAction κ (p.val+q.val) r.val = dunklAction κ p.val r.val + dunklAction κ q.val r.val
    simp
  map_mul' p q := by
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change dunklAction κ (p.val*q.val) r.val = dunklAction κ p.val (dunklAction κ q.val r.val)
    exact dunklAction_mul_apply κ p.val q.val r.val
  commutes' c := by
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    change dunklAction κ (C c) q.val = c • q.val
    simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem symmetricDunklPolynomialAction_coe (κ : ℝ) (σ : Type*)
    [Fintype σ] [DecidableEq σ] (p q : symmetricSubalgebra σ ℝ) :
    (symmetricDunklPolynomialAction κ σ p q).val = dunklAction κ p.val q.val := rfl

/-- The restricted polynomial action at a power sum is the previously
constructed actual restricted power-sum operator, including index zero. -/
theorem symmetricDunklPolynomialAction_psum (κ : ℝ) (N k : ℕ) :
    symmetricDunklPolynomialAction κ (Fin N) ⟨psum (Fin N) ℝ k,psum_isSymmetric (Fin N) ℝ k⟩ =
      symmetricDunklPowerSumOperator κ N k := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  change dunklAction κ (psum (Fin N) ℝ k) q.val = dunklPowerSumOperator κ k q.val
  rw [dunklPowerSumOperator_eq_action]

/-- ALL symmetric polynomial Dunkl operators intertwine through the actual
canonical DA link. Every positive-power input is proved, not assumed. -/
theorem dixonAndersonPolynomialLinearMap_symmetricAction (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin (N+1)) ℝ) :
    (symmetricDunklPolynomialAction t.val (Fin (N+1)) p).comp
        (dixonAndersonPolynomialLinearMap t N) =
      (dixonAndersonPolynomialLinearMap t N).comp
        (symmetricDunklPolynomialAction t.val (Fin N) (zeroLastSymmetricPolynomialMap N p)) := by
  apply symmetricOperatorIntertwining_of_positive_powerSums
    (dixonAndersonPolynomialLinearMap t N)
    (symmetricDunklPolynomialAction t.val (Fin (N+1)))
    ((symmetricDunklPolynomialAction t.val (Fin N)).comp (zeroLastSymmetricPolynomialMap N))
    _ p
  intro k
  have hz : zeroLastSymmetricPolynomialMap (R := ℝ) N
      ⟨psum (Fin (N+1)) ℝ (k+1),psum_isSymmetric (Fin (N+1)) ℝ (k+1)⟩ =
        ⟨psum (Fin N) ℝ (k+1),psum_isSymmetric (Fin N) ℝ (k+1)⟩ :=
    Subtype.ext (zeroLastPolynomialMap_psum_positive N k)
  change (symmetricDunklPolynomialAction t.val (Fin (N+1)) _).comp _ =
    (dixonAndersonPolynomialLinearMap t N).comp
      (symmetricDunklPolynomialAction t.val (Fin N) (zeroLastSymmetricPolynomialMap N _))
  rw [hz, symmetricDunklPolynomialAction_psum, symmetricDunklPolynomialAction_psum]
  exact dixonAndersonPolynomialLinearMap_powerSum t N (k+1) (Nat.zero_lt_succ k)

theorem dixonAndersonPolynomialLinearMap_symmetricAction_apply (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin (N+1)) ℝ) (q : symmetricSubalgebra (Fin N) ℝ) :
    symmetricDunklPolynomialAction t.val (Fin (N+1)) p (dixonAndersonPolynomialLinearMap t N q) =
      dixonAndersonPolynomialLinearMap t N
        (symmetricDunklPolynomialAction t.val (Fin N) (zeroLastSymmetricPolynomialMap N p) q) :=
  congrArg (fun F => F q) (dixonAndersonPolynomialLinearMap_symmetricAction t N p)

/-- The actual all-weak-row integral identity for every symmetric polynomial
operator; its lower-rank symbol is the exact zero-final-variable specialization. -/
theorem integral_symmetricAction_actualWeightedRootKernel (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin (N+1)) ℝ) (q : symmetricSubalgebra (Fin N) ℝ)
    (b : Row (N+1)) :
    (∫ a : Row N, eval a.val
      (dunklAction t.val (zeroLastPolynomialMap N p.val) q.val)
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
      eval b.val (dunklAction t.val p.val (dixonAndersonPolynomialLinearMap t N q).val) := by
  have h := congrArg (fun r : symmetricSubalgebra (Fin (N+1)) ℝ => eval b.val r.val)
    (dixonAndersonPolynomialLinearMap_symmetricAction_apply t N p q)
  exact (dixonAndersonPolynomialLinearMap_integral t N
    (symmetricDunklPolynomialAction t.val (Fin N) (zeroLastSymmetricPolynomialMap N p) q) b).trans h.symm

/-- Source-facing actual DA specialization, including signed and repeated
upper coordinates and every symmetric polynomial operator. -/
theorem integral_symmetricAction_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (p : symmetricSubalgebra (Fin (n+2)) ℝ) (q : symmetricSubalgebra (Fin (n+1)) ℝ)
    (b : Row (n+2)) :
    (∫ a : Row (n+1), eval a.val
      (dunklAction t.val (zeroLastPolynomialMap (n+1) p.val) q.val)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      eval b.val (dunklAction t.val p.val (dixonAndersonPolynomialLinearMap t (n+1) q).val) :=
  integral_symmetricAction_actualWeightedRootKernel t (n+1) p q b

end OrbitalBeta.Foundations
