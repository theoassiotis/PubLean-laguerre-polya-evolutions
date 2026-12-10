module
public import CauchyMoments.CayleyTopology
public import CauchyMoments.HermitianMeasureInvariance
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Actual Cayley equivariance and the base pushforward

Matrix inversion commutes with the actual unitary algebra automorphism,
giving the literal Cayley conjugacy formula. The base pushforward is
explicitly the map of the normalized endpoint determinant law; probability
and conjugation invariance are proved. Its genuine Haar property is
proved separately in CayleyHaar, rather than included in a definition.
-/

public section
noncomputable section
open Matrix MeasureTheory
namespace CauchyMoments

theorem hermitianCayleyMatrix_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : HermitianMatrix N) :
    hermitianCayleyMatrix (hermitianConjugate U H)=
      Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U (hermitianCayleyMatrix H) := by
  let phi := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U
  have hinv (A : Matrix (Fin N) (Fin N) ℂ) : phi A⁻¹=(phi A)⁻¹ := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact map_ringInverse phi A
  change hermitianCayleyMatrix (hermitianConjugate U H)=phi (hermitianCayleyMatrix H)
  unfold hermitianCayleyMatrix
  rw [map_mul,hinv,map_add,map_sub,map_smul,map_one]
  rfl

theorem hermitianCayley_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : HermitianMatrix N) :
    hermitianCayley (hermitianConjugate U H)=U*hermitianCayley H*star U := by
  apply Subtype.ext
  exact hermitianCayleyMatrix_conjugate U H

/-- The actual base-law Cayley pushforward. Haar identification is a separate
theorem, not part of this definition or a premise of its invariance proofs. -/
@[expose] def cayleyBaseMeasure (N : ℕ) : Measure (Matrix.unitaryGroup (Fin N) ℂ) :=
  Measure.map hermitianCayley (hermitianCauchyBaseMeasure N)

instance cayleyBaseMeasure_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (cayleyBaseMeasure N) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_hermitianCayley N).measurable.aemeasurable).mpr inferInstance

theorem continuous_unitaryConjugation {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Continuous (fun V : Matrix.unitaryGroup (Fin N) ℂ => U*V*star U) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem map_cayleyBaseMeasure_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Measure.map (fun V => U*V*star U) (cayleyBaseMeasure N)=cayleyBaseMeasure N := by
  rw [cayleyBaseMeasure,Measure.map_map (continuous_unitaryConjugation U).measurable
    (continuous_hermitianCayley N).measurable]
  have he : (fun H : HermitianMatrix N => U*hermitianCayley H*star U)=
      (fun H => hermitianCayley (hermitianConjugate U H)) :=
    funext (fun H => (hermitianCayley_conjugate U H).symm)
  change Measure.map (fun H : HermitianMatrix N => U*hermitianCayley H*star U) _=_
  rw [he]
  change Measure.map (hermitianCayley ∘ hermitianConjugate U) _=_
  rw [←Measure.map_map (continuous_hermitianCayley N).measurable (measurable_hermitianConjugate U),
    map_hermitianCauchyBaseMeasure_conjugate]

end CauchyMoments
end
