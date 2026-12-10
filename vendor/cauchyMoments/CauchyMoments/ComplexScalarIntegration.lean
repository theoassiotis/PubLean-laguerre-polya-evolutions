module
public import CauchyMoments.ComplexBorderIntegration
public import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Positivity

/-!
# Real Jacobian of complex border scaling

The actual coordinatewise map z↦qz on complex n-space has real determinant
normSq(q)^n. The additive-Haar linear-map formula gives its exact volume
map and arbitrary-test nonnegative Jacobian integral. Nonzero q is supplied
explicitly; no unitary phase or scaling Jacobian is assumed.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

@[expose] def complexScalarRealLinearMap (n : ℕ) (q : ℂ) :
    (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
  (q • (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))).restrictScalars ℝ

theorem complexScalarRealLinearMap_det (n : ℕ) (q : ℂ) :
    LinearMap.det (complexScalarRealLinearMap n q)=Complex.normSq q^n := by
  unfold complexScalarRealLinearMap
  rw [LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id,mul_one,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Algebra.norm_complex_eq]
  exact map_pow Complex.normSq q n

theorem map_complex_smul_volume (n : ℕ) (q : ℂ) (hq : q≠0) :
    Measure.map (fun z : Fin n → ℂ => q • z) volume=
      ENNReal.ofReal ((Complex.normSq q^n)⁻¹) • (volume : Measure (Fin n → ℂ)) := by
  have hpos : 0<Complex.normSq q^n := pow_pos (Complex.normSq_pos.mpr hq) n
  change Measure.map (complexScalarRealLinearMap n q : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) volume=_
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (by rw [complexScalarRealLinearMap_det]; exact hpos.ne'),complexScalarRealLinearMap_det,
    abs_of_pos (inv_pos.mpr hpos)]

theorem lintegral_complex_smul (n : ℕ) (q : ℂ) (hq : q≠0) (g : (Fin n → ℂ) → ℝ≥0∞) :
    (∫⁻ z : Fin n → ℂ,ENNReal.ofReal (Complex.normSq q^n)*g (q • z))=∫⁻ z,g z := by
  let f := complexScalarRealLinearMap n q
  have hpos : 0<Complex.normSq q^n := pow_pos (Complex.normSq_pos.mpr hq) n
  have hf : LinearMap.det f≠0 := by rw [complexScalarRealLinearMap_det]; exact hpos.ne'
  let e := (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : (Fin n → ℂ) → (Fin n → ℂ))=(fun z => q • z) := rfl
  have hi := lintegral_map_equiv (μ := (volume : Measure (Fin n → ℂ))) g e
  rw [he,map_complex_smul_volume n q hq,lintegral_smul_measure,smul_eq_mul] at hi
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←hi,←mul_assoc,
    ←ENNReal.ofReal_mul hpos.le,mul_inv_cancel₀ hpos.ne',ENNReal.ofReal_one,one_mul]

end CauchyMoments
end
