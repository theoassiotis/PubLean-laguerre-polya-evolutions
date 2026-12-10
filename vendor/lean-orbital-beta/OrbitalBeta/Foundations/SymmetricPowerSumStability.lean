module

public import OrbitalBeta.Foundations.SymmetricPowerSumGeneration

/-! Setting the final variable to zero preserves symmetric polynomials and
every positive power sum. The zero-th power sum is deliberately excluded. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R : Type*} [Field R] [CharZero R]

def zeroLastPolynomialMap (N : ℕ) :
    MvPolynomial (Fin (N+1)) R →ₐ[R] MvPolynomial (Fin N) R :=
  aeval (Fin.lastCases 0 (fun i : Fin N => X i))

omit [CharZero R] in
@[simp] theorem zeroLastPolynomialMap_X_castSucc (N : ℕ) (i : Fin N) :
    zeroLastPolynomialMap (R := R) N (X i.castSucc) = X i := by
  simp [zeroLastPolynomialMap]

omit [CharZero R] in
@[simp] theorem zeroLastPolynomialMap_X_last (N : ℕ) :
    zeroLastPolynomialMap (R := R) N (X (Fin.last N)) = 0 := by
  simp [zeroLastPolynomialMap]

omit [CharZero R] in
@[simp] theorem zeroLastPolynomialMap_psum_positive (N k : ℕ) :
    zeroLastPolynomialMap (R := R) N (psum (Fin (N+1)) R (k+1)) =
      psum (Fin N) R (k+1) := by
  simp [psum, Fin.sum_univ_castSucc]

omit [CharZero R] in
theorem zeroLastPolynomialMap_aeval_positive_psum (N : ℕ) (q : MvPolynomial ℕ R) :
    zeroLastPolynomialMap N (aeval (fun k : ℕ => psum (Fin (N+1)) R (k+1)) q) =
      aeval (fun k : ℕ => psum (Fin N) R (k+1)) q := by
  have h : (zeroLastPolynomialMap (R := R) N).comp
      (aeval (fun k : ℕ => psum (Fin (N+1)) R (k+1))) =
      aeval (fun k : ℕ => psum (Fin N) R (k+1)) := by
    ext k
    simp
  exact congrArg (fun f => f q) h

theorem zeroLastPolynomialMap_preserves_isSymmetric (N : ℕ)
    (p : MvPolynomial (Fin (N+1)) R) (hp : p.IsSymmetric) :
    (zeroLastPolynomialMap N p).IsSymmetric := by
  obtain ⟨q,rfl⟩ := exists_polynomial_positive_psum p hp
  rw [zeroLastPolynomialMap_aeval_positive_psum]
  clear hp
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C, algebraMap_eq] using (MvPolynomial.IsSymmetric.C (σ := Fin N) c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p k hp => simpa only [map_mul, aeval_X] using hp.mul (psum_isSymmetric (Fin N) R (k+1))

def zeroLastSymmetricPolynomialMap (N : ℕ) :
    symmetricSubalgebra (Fin (N+1)) R →ₐ[R] symmetricSubalgebra (Fin N) R where
  toFun p := ⟨zeroLastPolynomialMap N p.val, zeroLastPolynomialMap_preserves_isSymmetric N p.val p.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' p q := Subtype.ext (map_add _ p.val q.val)
  map_mul' p q := Subtype.ext (map_mul _ p.val q.val)
  commutes' c := Subtype.ext ((zeroLastPolynomialMap N).commutes c)

end OrbitalBeta.Foundations
