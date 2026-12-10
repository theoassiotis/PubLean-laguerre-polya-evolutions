module
public import CauchyMoments.UnitaryDiagonalization
public import CauchyMoments.CayleyPhaseInvariance

/-!
# Full left invariance of the actual base Cayley law

The actual left-translation stabilizer is a subgroup. Conjugation invariance,
the proved first-coordinate phase law, scalar square-root coverage and
permutation conjugacy supply every coordinate phase. The actual diagonal
torus decomposition and proved unitary diagonalization give invariance under
every unitary matrix, with no left-invariance or spectral-decomposition
hypothesis added to the final root.
-/

public section
noncomputable section
open Matrix MeasureTheory
namespace CauchyMoments

/-- The actual subgroup of unitary left translations preserving a measure. -/
@[expose] def unitaryMeasureStabilizer (N : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ)) :
    Subgroup (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := {V | Measure.map (fun U => V*U) μ=μ}
  one_mem' := by simp
  mul_mem' := by
    intro V W hV hW
    have hVM : Measurable (fun U : Matrix.unitaryGroup (Fin N) ℂ => V*U) :=
      (continuous_const.mul continuous_id).measurable
    have hWM : Measurable (fun U : Matrix.unitaryGroup (Fin N) ℂ => W*U) :=
      (continuous_const.mul continuous_id).measurable
    have he : (fun U : Matrix.unitaryGroup (Fin N) ℂ => (V*W)*U)=
        (fun U => V*U) ∘ (fun U => W*U) := funext (fun U => mul_assoc V W U)
    change Measure.map (fun U => (V*W)*U) μ=μ
    rw [he,←Measure.map_map hVM hWM,hW,hV]
  inv_mem' := by
    intro V hV
    have hVM : Measurable (fun U : Matrix.unitaryGroup (Fin N) ℂ => V*U) :=
      (continuous_const.mul continuous_id).measurable
    have hIM : Measurable (fun U : Matrix.unitaryGroup (Fin N) ℂ => V⁻¹*U) :=
      (continuous_const.mul continuous_id).measurable
    have hi := congrArg (fun ν => Measure.map (fun U => V⁻¹*U) ν) hV
    rw [Measure.map_map hIM hVM] at hi
    have he : ((fun U : Matrix.unitaryGroup (Fin N) ℂ => V⁻¹*U) ∘ (fun U => V*U))=id := by
      funext U
      simp
    rw [he,Measure.map_id] at hi
    exact hi.symm

theorem cayleyBaseStabilizer_conjugate {N : ℕ} (Q V : Matrix.unitaryGroup (Fin N) ℂ)
    (hV : V∈unitaryMeasureStabilizer N (cayleyBaseMeasure N)) :
    Q*V*star Q∈unitaryMeasureStabilizer N (cayleyBaseMeasure N) := by
  have hQ : MeasurePreserving (fun U => Q*U*star Q) (cayleyBaseMeasure N) (cayleyBaseMeasure N) :=
    ⟨(continuous_unitaryConjugation Q).measurable,map_cayleyBaseMeasure_conjugate Q⟩
  have hQs : MeasurePreserving (fun U => star Q*U*star (star Q)) (cayleyBaseMeasure N) (cayleyBaseMeasure N) :=
    ⟨(continuous_unitaryConjugation (star Q)).measurable,map_cayleyBaseMeasure_conjugate (star Q)⟩
  have hVL : MeasurePreserving (fun U => V*U) (cayleyBaseMeasure N) (cayleyBaseMeasure N) :=
    ⟨(continuous_const.mul continuous_id).measurable,hV⟩
  have he : (fun U : Matrix.unitaryGroup (Fin N) ℂ => (Q*V*star Q)*U)=
      (fun U => Q*U*star Q) ∘ (fun U => V*U) ∘ (fun U => star Q*U*star (star Q)) := by
    funext U
    simp [Function.comp_def,Unitary.star_eq_inv,mul_assoc]
  change Measure.map (fun U => (Q*V*star Q)*U) (cayleyBaseMeasure N)=cayleyBaseMeasure N
  rw [he]
  exact (hQ.comp (hVL.comp hQs)).map_eq

theorem coordinateUnitary_zero_mem_cayleyBaseStabilizer (n : ℕ) (u : unitary ℂ) :
    coordinateUnitary (0:Fin (n+1)) u∈unitaryMeasureStabilizer (n+1) (cayleyBaseMeasure (n+1)) := by
  obtain ⟨c,t,hc,hu⟩ := exists_phaseScalar_sq u
  change Measure.map (fun U => coordinateUnitary (0:Fin (n+1)) u*U) (cayleyBaseMeasure (n+1))=_
  rw [coordinateUnitary_zero_eq_phase n u c t hc hu]
  exact map_cayleyBaseMeasure_phase c t hc

theorem coordinateUnitary_mem_cayleyBaseStabilizer {N : ℕ} (j : Fin N) (u : unitary ℂ) :
    coordinateUnitary j u∈unitaryMeasureStabilizer N (cayleyBaseMeasure N) := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    have h0 := coordinateUnitary_zero_mem_cayleyBaseStabilizer n u
    have hp := cayleyBaseStabilizer_conjugate (permutationUnitary (Equiv.swap (0:Fin (n+1)) j)) _ h0
    rw [permutationUnitary_conj_coordinate] at hp
    simpa using hp

theorem map_cayleyBaseMeasure_mul_left {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ) :
    Measure.map (fun U => V*U) (cayleyBaseMeasure N)=cayleyBaseMeasure N := by
  obtain ⟨Q,f,rfl⟩ := exists_unitary_diagonalization V
  exact cayleyBaseStabilizer_conjugate Q _
    (diagonalUnitaryHom_mem_of_coordinate (unitaryMeasureStabilizer N (cayleyBaseMeasure N))
      (fun j u => coordinateUnitary_mem_cayleyBaseStabilizer j u) f)

instance cayleyBaseMeasure_isMulLeftInvariant (N : ℕ) : Measure.IsMulLeftInvariant (cayleyBaseMeasure N) where
  map_mul_left_eq_self := fun V => map_cayleyBaseMeasure_mul_left V

end CauchyMoments
end
