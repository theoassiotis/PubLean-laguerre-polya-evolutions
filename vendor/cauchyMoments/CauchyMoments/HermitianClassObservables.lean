module
public import CauchyMoments.HermitianCauchyMeasure
public import CauchyMoments.HermitianConjugation
public import CauchyMoments.HermitianBorderSpectrum
import Mathlib.Tactic.Ring
/-!
# Class functions and diagonal Hermitian observables

The literal determinant density is invariant under actual unitary
conjugation. Equal characteristic polynomials identify the values of any
Hermitian class function, so diagonal class functions are invariant under
permutations of their real entries.

The canonical spectral tuple of a diagonal matrix is identified with its
entries as a multiset. This preserves multiplicities and proves the actual
complex functional-calculus trace formula for every function on the real
spectrum, without identifying an ordered eigenvalue tuple pointwise with an
arbitrary input tuple. The source absolute-power trace and diagonal density
formulas follow in every size. No spectral measure bridge is assumed here.
-/

public section
noncomputable section
open Matrix Polynomial
namespace CauchyMoments

theorem det_unitary_conjugation {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det (Unitary.conjStarAlgAut ℂ _ U D)=Matrix.det D := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  calc
    _ = Matrix.det D*(Matrix.det (U:Matrix (Fin N) (Fin N) ℂ)*
        Matrix.det (star (U:Matrix (Fin N) (Fin N) ℂ))) := by ring
    _ = Matrix.det D := by
      rw [←Matrix.det_mul, ←Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one, mul_one]

theorem hermitianCauchyDensity_conjugate (s : ℝ) (N : ℕ) (hs : 0<s)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (H : HermitianMatrix N) :
    hermitianCauchyDensity s N hs (hermitianConjugate U H)=hermitianCauchyDensity s N hs H := by
  let phi := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U
  have he : 1+(hermitianConjugate U H:Matrix (Fin N) (Fin N) ℂ)^2 =
      phi (1+(H:Matrix (Fin N) (Fin N) ℂ)^2) := by
    rw [map_add, map_one, map_pow]
    rfl
  unfold hermitianCauchyDensity
  rw [he, det_unitary_conjugation]

theorem hermitianClassFunction_cauchyDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    HermitianClassFunction (hermitianCauchyDensity s N hs) :=
  fun U H => hermitianCauchyDensity_conjugate s N hs U H

theorem hermitianDiagonal_eigenvalues_multiset {N : ℕ} (lam : Fin N→ℝ) :
    Finset.univ.val.map (hermitianDiagonal lam).isHermitian.eigenvalues = Finset.univ.val.map lam := by
  let H := hermitianDiagonal lam
  have hcan := H.isHermitian.roots_charpoly_eq_eigenvalues
  have hdiag : (H:Matrix (Fin N) (Fin N) ℂ).charpoly.roots =
      Multiset.map (fun i => (lam i:ℂ)) Finset.univ.val := by
    change (Matrix.diagonal (fun i => (lam i:ℂ))).charpoly.roots=_
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hr := congrArg (Multiset.map Complex.re) (hcan.symm.trans hdiag)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re, H] using hr

theorem trace_hermitianComplexCFC_diagonal {N : ℕ} (lam : Fin N→ℝ) (f : ℝ→ℂ) :
    Matrix.trace (hermitianComplexCFC (hermitianDiagonal lam:Matrix (Fin N) (Fin N) ℂ)
      (hermitianDiagonal lam).isHermitian f)=∑ i : Fin N, f (lam i) := by
  rw [trace_hermitianComplexCFC]
  have he := congrArg (fun m : Multiset ℝ => (m.map f).sum) (hermitianDiagonal_eigenvalues_multiset lam)
  simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using he

theorem trace_hermitianMomentObservable_diagonal {N : ℕ} (lam : Fin N→ℝ) (k : ℂ) :
    Matrix.trace (hermitianMomentObservable (hermitianDiagonal lam:Matrix (Fin N) (Fin N) ℂ)
      (hermitianDiagonal lam).isHermitian k)=
      ∑ i : Fin N, (((|lam i|:ℝ):ℂ)^(2*k+2)+((|lam i|:ℝ):ℂ)^(2*k)) := by
  exact trace_hermitianComplexCFC_diagonal lam _

theorem hermitianCauchyDensity_diagonal (s : ℝ) (N : ℕ) (hs : 0<s) (lam : Fin N→ℝ) :
    hermitianCauchyDensity s N hs (hermitianDiagonal lam)=
      (∏ i : Fin N, cauchyWeight (s+(N:ℝ)) (lam i))/printedCauchyMatrixNormalizer s N := by
  rw [hermitianCauchyDensity_spectral]
  congr 1
  have he := congrArg (fun m : Multiset ℝ => (m.map (cauchyWeight (s+(N:ℝ)))).prod)
    (hermitianDiagonal_eigenvalues_multiset lam)
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using he

theorem HermitianClassFunction.eq_of_charpoly_eq {N : ℕ} {E : Type*}
    {F : HermitianMatrix N→E} (hF : HermitianClassFunction F) (H K : HermitianMatrix N)
    (hchar : (H:Matrix (Fin N) (Fin N) ℂ).charpoly=(K:Matrix (Fin N) (Fin N) ℂ).charpoly) :
    F H=F K := by
  obtain ⟨U,hU⟩ := unitary_similarity_of_isHermitian_charpoly_eq
    (H:Matrix (Fin N) (Fin N) ℂ) (K:Matrix (Fin N) (Fin N) ℂ) H.isHermitian K.isHermitian hchar
  have he : H=hermitianConjugate U K := Subtype.ext hU
  rw [he]
  exact hF U K

theorem HermitianClassFunction.diagonal_permutation {N : ℕ} {E : Type*}
    {F : HermitianMatrix N→E} (hF : HermitianClassFunction F) (lam : Fin N→ℝ)
    (sigma : Equiv.Perm (Fin N)) :
    F (hermitianDiagonal (fun i => lam (sigma i)))=F (hermitianDiagonal lam) := by
  apply hF.eq_of_charpoly_eq
  change (Matrix.diagonal (fun i => (lam (sigma i):ℂ))).charpoly=
    (Matrix.diagonal (fun i => (lam i:ℂ))).charpoly
  simp only [Matrix.charpoly_diagonal]
  exact Equiv.prod_comp sigma (fun i : Fin N => X-C (lam i:ℂ))

theorem continuous_hermitianDiagonal (N : ℕ) : Continuous (@hermitianDiagonal N) := by
  apply Continuous.subtype_mk
  fun_prop

theorem measurable_hermitianDiagonal (N : ℕ) : Measurable (@hermitianDiagonal N) :=
  (continuous_hermitianDiagonal N).measurable

end CauchyMoments
end
