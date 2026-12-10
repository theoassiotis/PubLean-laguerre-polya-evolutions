module

public import MatrixBougerol.HermitianAffineExpectation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Actual mixed-moment integrability for Hermitian affine expectations. The
finite-prefix source moment producers discharge these analytic inputs. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments

namespace MatrixBougerol.HermitianAffineExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The source sixteenth moment yields an actual eighth moment of the
Hermitian conjugation operator, including measurability. -/
theorem conjugation_memLp_eight (N : ℕ) (L : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hLm : StronglyMeasurable L) (hL : Integrable (fun ω => ‖L ω‖^16) P) :
    MemLp (fun ω => conjugation N (L ω)) 8 P := by
  let : ENNReal.HolderTriple 16 16 8 := ⟨by
    rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num]
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← add_mul,ENNReal.inv_two_add_inv_two,one_mul]⟩
  have hl16 : MemLp L 16 P :=
    (integrable_norm_rpow_iff hLm.aestronglyMeasurable (by norm_num) (by norm_num)).mp
      (by simpa using hL)
  have hl8 : MemLp (fun ω => ‖L ω‖ * ‖L ω‖) 8 P := hl16.norm.mul hl16.norm
  apply hl8.mono (f := fun ω => conjugation N (L ω)) ((continuous_conjugation N).comp_stronglyMeasurable hLm).aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs,abs_mul,abs_norm,pow_two] using norm_conjugation_le N (L ω)

omit [IsProbabilityMeasure P] in
theorem translation_memLp_eight (N : ℕ) (F : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hFm : StronglyMeasurable F) (hF : Integrable (fun ω => ‖F ω‖^8) P) :
    MemLp (fun ω => translation N (F ω)) 8 P := by
  have hf8 : MemLp F 8 P :=
    (integrable_norm_rpow_iff hFm.aestronglyMeasurable (by norm_num) (by norm_num)).mp
      (by simpa using hF)
  apply hf8.mono ((continuous_translation N).comp_stronglyMeasurable hFm).aestronglyMeasurable
  exact Eventually.of_forall fun ω => norm_translation_le N (F ω)

/-- Hölder produces precisely the two mixed moments needed for squared
spatial decay of both actual derivatives. -/
theorem mixed_moments_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A C : Ω → E →L[ℝ] E) (F : Ω → E)
    (hA : MemLp A 8 P) (hC : MemLp C 8 P) (hF : MemLp F 8 P) (R : ℝ) :
    Integrable (fun ω => ‖A ω‖ * (1 + ‖C ω‖ * (R + ‖F ω‖))^2) P ∧
    Integrable (fun ω => ‖A ω‖^2 * (1 + ‖C ω‖ * (R + ‖F ω‖))^2) P := by
  let : ENNReal.HolderTriple 8 8 4 := ⟨by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num]
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← add_mul,ENNReal.inv_two_add_inv_two,one_mul]⟩
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← add_mul,ENNReal.inv_two_add_inv_two,one_mul]⟩
  let : ENNReal.HolderTriple 2 2 1 := inferInstance
  have hRF : MemLp (fun ω => R + ‖F ω‖) 8 P := (memLp_const R).add hF.norm
  have hCF : MemLp (fun ω => ‖C ω‖ * (R + ‖F ω‖)) 4 P := hC.norm.mul hRF
  have hB : MemLp (fun ω => 1 + ‖C ω‖ * (R + ‖F ω‖)) 4 P := (memLp_const 1).add hCF
  have hB2 : MemLp (fun ω => (1 + ‖C ω‖ * (R + ‖F ω‖))^2) 2 P := by
    exact (hB.mul hB).ae_eq (Eventually.of_forall fun ω => by simp only [Pi.mul_apply,pow_two])
  have hA2 : MemLp (fun ω => ‖A ω‖) 2 P := hA.norm.mono_exponent (by norm_num)
  have hA4 : MemLp (fun ω => ‖A ω‖) 4 P := hA.norm.mono_exponent (by norm_num)
  have hA22 : MemLp (fun ω => ‖A ω‖^2) 2 P := by
    exact (hA4.mul hA4).ae_eq (Eventually.of_forall fun ω => by simp only [Pi.mul_apply,pow_two])
  have hi1 : MemLp (fun ω => ‖A ω‖ * (1 + ‖C ω‖ * (R + ‖F ω‖))^2) 1 P := hA2.mul hB2
  have hi2 : MemLp (fun ω => ‖A ω‖^2 * (1 + ‖C ω‖ * (R + ‖F ω‖))^2) 1 P := hA22.mul hB2
  exact ⟨hi1.integrable le_rfl,hi2.integrable le_rfl⟩

end MatrixBougerol.HermitianAffineExpectation
