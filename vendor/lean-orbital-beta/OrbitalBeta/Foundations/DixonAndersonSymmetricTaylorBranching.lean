module

public import OrbitalBeta.Foundations.DixonAndersonPolynomialHomogeneity
public import OrbitalBeta.Foundations.SymmetricDunklTaylorPolynomial
public import OrbitalBeta.Foundations.ZeroLastPolynomialEvaluation
public import OrbitalBeta.Foundations.DixonAndersonSymmetricPolynomialIntertwining

/-! Actual polynomial-link transport of the Dunkl pairing and homogeneous
symmetric Taylor branching under exact extension of the spectrum by zero. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
namespace OrbitalBeta.Foundations
open Draft

/-- Constant-coefficient preservation transports the actual Dunkl pairing
whenever an actual polynomial action image is supplied. The final branching
application supplies these two displayed action identities internally. -/
theorem dunklPairing_dixonAndersonPolynomialLinearMap_of_actionImage
    (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin (N+1)) ℝ)
    (q r : symmetricSubalgebra (Fin N) ℝ)
    (hr : dunklAction t.val (zeroLastPolynomialMap N p.val) q.val = r.val)
    (himage : dunklAction t.val p.val (dixonAndersonPolynomialLinearMap t N q).val =
      (dixonAndersonPolynomialLinearMap t N r).val) :
    dunklPairing t.val p.val (dixonAndersonPolynomialLinearMap t N q).val =
      dunklPairing t.val (zeroLastPolynomialMap N p.val) q.val := by
  unfold dunklPairing
  rw [himage, coeff_zero_dixonAndersonPolynomialLinearMap, hr]

/-- The actual all-symmetric intertwining supplies the pairing transport,
with no action-image hypothesis left in the statement. -/
theorem dunklPairing_dixonAndersonPolynomialLinearMap (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin (N+1)) ℝ)
    (q : symmetricSubalgebra (Fin N) ℝ) :
    dunklPairing t.val p.val (dixonAndersonPolynomialLinearMap t N q).val =
      dunklPairing t.val (zeroLastPolynomialMap N p.val) q.val := by
  let r := symmetricDunklPolynomialAction t.val (Fin N) (zeroLastSymmetricPolynomialMap N p) q
  apply dunklPairing_dixonAndersonPolynomialLinearMap_of_actionImage t N p q r
  · rfl
  · exact congrArg
      (fun s : symmetricSubalgebra (Fin (N+1)) ℝ => s.val)
      (dixonAndersonPolynomialLinearMap_symmetricAction_apply t N p q)

/-- The actual canonical link sends the constructed lower-rank symmetric
homogeneous Taylor coefficient to the upper coefficient with spectrum extended
by one EXACT zero. This is a fixed polynomial identity, not a rank-family claim. -/
theorem dixonAndersonPolynomialLinearMap_symmetricDunklHomogeneousTaylor
    (t : PositiveTheta) (N : ℕ) (a : Fin N → ℝ) (n : ℕ) :
    (dixonAndersonPolynomialLinearMap t N
      ⟨symmetricDunklHomogeneousTaylor t.val t.property.le a n,
        symmetricDunklHomogeneousTaylor_isSymmetric t.val t.property.le a n⟩).val =
      symmetricDunklHomogeneousTaylor t.val t.property.le (Fin.lastCases 0 a) n := by
  let q : symmetricSubalgebra (Fin N) ℝ :=
    ⟨symmetricDunklHomogeneousTaylor t.val t.property.le a n,
      symmetricDunklHomogeneousTaylor_isSymmetric t.val t.property.le a n⟩
  change (dixonAndersonPolynomialLinearMap t N q).val = _
  apply symmetricDunklHomogeneousTaylor_unique t.val t.property.le (Fin.lastCases 0 a) n
  · exact isHomogeneous_dixonAndersonPolynomialLinearMap t N n q
      (symmetricDunklHomogeneousTaylor_isHomogeneous t.val t.property.le a n)
  · exact (dixonAndersonPolynomialLinearMap t N q).property
  · intro p hp hps
    calc
      _ = dunklPairing t.val (zeroLastPolynomialMap N p) q.val :=
        dunklPairing_dixonAndersonPolynomialLinearMap t N ⟨p,hps⟩ q
      _ = eval a (zeroLastPolynomialMap N p) :=
        dunklPairing_symmetricDunklHomogeneousTaylor t.val t.property.le a n _
          (zeroLastPolynomialMap_isHomogeneous N n p hp)
          (zeroLastPolynomialMap_preserves_isSymmetric N p hps)
      _ = _ := eval_zeroLastPolynomialMap N p a

/-- Actual ALL weak-row moment branching for the constructed homogeneous
symmetric coefficients. Signed coordinates and repeated entries are included. -/
theorem integral_symmetricDunklHomogeneousTaylor_actualWeightedRootKernel
    (t : PositiveTheta) (N : ℕ) (a : Fin N → ℝ) (n : ℕ) (b : Row (N+1)) :
    (∫ y : Row N, eval y.val (symmetricDunklHomogeneousTaylor t.val t.property.le a n)
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
      eval b.val (symmetricDunklHomogeneousTaylor t.val t.property.le (Fin.lastCases 0 a) n) := by
  have h := dixonAndersonPolynomialLinearMap_integral t N
    ⟨symmetricDunklHomogeneousTaylor t.val t.property.le a n,
      symmetricDunklHomogeneousTaylor_isSymmetric t.val t.property.le a n⟩ b
  rw [dixonAndersonPolynomialLinearMap_symmetricDunklHomogeneousTaylor] at h
  exact h

/-- Exact source-facing actual DA-kernel coefficient branching. -/
theorem integral_symmetricDunklHomogeneousTaylor_dixonAnderson
    (t : PositiveTheta) (r : ℕ) (a : Fin (r+1) → ℝ) (n : ℕ) (b : Row (r+2)) :
    (∫ y : Row (r+1), eval y.val (symmetricDunklHomogeneousTaylor t.val t.property.le a n)
      ∂OrbitalBeta.dixonAnderson (.finite t) r b) =
      eval b.val (symmetricDunklHomogeneousTaylor t.val t.property.le (Fin.lastCases 0 a) n) :=
  integral_symmetricDunklHomogeneousTaylor_actualWeightedRootKernel t (r+1) a n b

end OrbitalBeta.Foundations
