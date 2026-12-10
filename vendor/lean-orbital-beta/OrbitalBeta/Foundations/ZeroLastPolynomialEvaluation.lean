module

public import OrbitalBeta.Foundations.SymmetricPowerSumStability
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Evaluation and homogeneous-degree compatibility of the actual final
variable specialization. These concern fixed polynomials, not arbitrary
families across varying ranks. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
variable {R : Type*} [Field R]

theorem eval_zeroLastPolynomialMap (N : ℕ) (p : MvPolynomial (Fin (N+1)) R)
    (a : Fin N → R) :
    eval a (zeroLastPolynomialMap N p) = eval (Fin.lastCases 0 a) p := by
  have h : (aeval a).comp (zeroLastPolynomialMap (R := R) N) =
      aeval (Fin.lastCases 0 a) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  exact congrArg (fun f => f p) h

theorem zeroLastPolynomialMap_isHomogeneous (N n : ℕ)
    (p : MvPolynomial (Fin (N+1)) R) (hp : p.IsHomogeneous n) :
    (zeroLastPolynomialMap N p).IsHomogeneous n := by
  let g : Fin (N+1) → MvPolynomial (Fin N) R := Fin.lastCases 0 (fun j => X j)
  have hg (i : Fin (N+1)) : (g i).IsHomogeneous 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [g, Fin.lastCases_last] using (isHomogeneous_zero (Fin N) R 1)
    · simpa only [g, Fin.lastCases_castSucc] using (isHomogeneous_X R j)
  simpa only [one_mul, zeroLastPolynomialMap, g] using hp.aeval g hg

end OrbitalBeta.Foundations
