module

public import OV.MatrixClassification
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.Data.Matrix.Basis

/-! # Invariant Hermitian laws are determined by their joint diagonal law

A real linear functional on Hermitian matrices is a real trace pairing.
Diagonalizing the Hermitian coefficient reduces its characteristic function
to the characteristic function of a linear combination of diagonal entries.
This uses finite-dimensional spectral theory, without an orbital boundary
classification or a diagonal-law assumption hidden in the definitions.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace OrbitalBetaRandomEntire.FiniteMatrix

open OV.MatrixModel

theorem measurable_matrixEntry {N : ℕ} (i j : Fin N) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

noncomputable def hermitianPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Hermitian N :=
  ⟨(2 : ℂ)⁻¹ • (A + star A), by
    change star ((2 : ℂ)⁻¹ • (A + star A)) = _
    rw [star_smul, star_add, star_star]
    norm_num
    rw [add_comm]⟩


def realDiagonal {N : ℕ} (A : Hermitian N) (i : Fin N) : ℝ := (A.val i i).re

theorem measurable_realDiagonal (N : ℕ) : Measurable (@realDiagonal N) :=
  Measurable.of_eval (fun i => Complex.continuous_re.measurable.comp
    ((measurable_matrixEntry i i).comp measurable_subtype_coe))

/-- Represent a complex linear functional by a trace coefficient. -/
theorem complex_dual_eq_trace {N : ℕ} (L : StrongDual ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ C : Matrix (Fin N) (Fin N) ℂ, ∀ A, L A = (C * A).trace := by
  let C : Matrix (Fin N) (Fin N) ℂ := fun i j => L (Matrix.single j i 1)
  refine ⟨C, fun A => ?_⟩
  have ha : A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ) := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single A
  calc
    L A = L (∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ)) := congrArg L ha
    _ = ∑ i, ∑ j, A i j * L (Matrix.single i j 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = (C * A).trace := by
      simp only [Matrix.trace, Matrix.diag, C]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      exact mul_comm _ _

theorem real_trace_hermitianPart {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (A : Hermitian N) :
    ((hermitianPart C).val * A.val).trace.re = (C * A.val).trace.re := by
  have hs : (star C * A.val).trace = star ((C * A.val).trace) := by
    calc
      _ = (A.val * star C).trace := Matrix.trace_mul_comm _ _
      _ = (star (C * A.val)).trace := by rw [star_mul, A.property.star_eq]
      _ = star ((C * A.val).trace) := Matrix.trace_conjTranspose _
  change (((2 : ℂ)⁻¹ • (C + star C)) * A.val).trace.re = _
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
  change ((2 : ℂ)⁻¹ * ((C * A.val).trace + (star C * A.val).trace)).re = _
  rw [hs]
  simp [Complex.mul_re]
  ring

theorem real_dual_eq_hermitian_trace {N : ℕ} (L : StrongDual ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ H : Hermitian N, ∀ A : Hermitian N, L A.val = (H.val * A.val).trace.re := by
  let K : StrongDual ℂ (Matrix (Fin N) (Fin N) ℂ) := L.extendRCLike
  obtain ⟨C, hc⟩ := complex_dual_eq_trace K
  refine ⟨hermitianPart C, fun A => ?_⟩
  rw [real_trace_hermitianPart, ← hc]
  exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L A.val).symm

theorem hermitian_trace_diagonalize {N : ℕ} (H : Hermitian N) :
    ∃ U : UnitaryMatrix N, ∃ w : Fin N → ℝ, ∀ A : Hermitian N,
      (H.val * A.val).trace.re = ∑ i, w i * realDiagonal (conjugate U A) i := by
  let V := H.property.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (H.property.eigenvalues i : ℂ))
  have hH : H.val = (V : Matrix (Fin N) (Fin N) ℂ) * D * star (V : Matrix (Fin N) (Fin N) ℂ) :=
    H.property.spectral_theorem
  refine ⟨star V, H.property.eigenvalues, fun A => ?_⟩
  have ht : (H.val * A.val).trace =
      (D * (star (V : Matrix (Fin N) (Fin N) ℂ) * A.val * (V : Matrix (Fin N) (Fin N) ℂ))).trace := by
    calc
      _ = ((V : Matrix (Fin N) (Fin N) ℂ) * (D * (star (V : Matrix (Fin N) (Fin N) ℂ) * A.val))).trace := by
        rw [hH]
        simp only [mul_assoc]
      _ = ((D * (star (V : Matrix (Fin N) (Fin N) ℂ) * A.val)) * (V : Matrix (Fin N) (Fin N) ℂ)).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc]
  rw [ht]
  simp [D, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, realDiagonal, conjugate,
    Unitary.coe_star, Complex.mul_re]

theorem real_dual_diagonalize {N : ℕ} (L : StrongDual ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ U : UnitaryMatrix N, ∃ w : Fin N → ℝ, ∀ A : Hermitian N,
      L A.val = ∑ i, w i * realDiagonal (conjugate U A) i := by
  obtain ⟨H, hh⟩ := real_dual_eq_hermitian_trace L
  obtain ⟨U, w, hu⟩ := hermitian_trace_diagonalize H
  exact ⟨U, w, fun A => (hh A).trans (hu A)⟩

/-- The *joint* diagonal law determines an invariant finite Hermitian law.
No independence, moment, density, or simple-spectrum assumption is required. -/
theorem invariant_eq_of_realDiagonal_law_eq {N : ℕ} (μ ν : Measure (Hermitian N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnitarilyInvariant μ) (hν : UnitarilyInvariant ν)
    (hd : μ.map realDiagonal = ν.map realDiagonal) : μ = ν := by
  have hmEntries : Measurable (fun (A : Hermitian N) (i j : Fin N) => A.val i j) :=
    Measurable.of_eval (fun i => Measurable.of_eval (fun j =>
      (measurable_matrixEntry i j).comp measurable_subtype_coe))
  have hsub : MeasurableEmbedding (fun (A : Hermitian N) (i j : Fin N) => A.val i j) :=
    hmEntries.measurableEmbedding (by
      intro A B h
      apply Subtype.ext
      ext i j
      exact congrFun (congrFun h i) j)
  apply hsub.map_injective
  apply Measure.ext_of_charFunDual (E := Fin N → Fin N → ℂ)
  funext L
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hmEntries.aemeasurable (by fun_prop),
    integral_map hmEntries.aemeasurable (by fun_prop)]
  let Lmat : StrongDual ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    { L.toLinearMap with cont := L.cont }
  obtain ⟨U, w, hw⟩ := real_dual_diagonalize Lmat
  let f : (Fin N → ℝ) → ℂ := fun v => Complex.exp ((∑ i, w i * v i : ℝ) * Complex.I)
  have hf : StronglyMeasurable f := by dsimp [f]; fun_prop
  have htest : StronglyMeasurable (fun A : Hermitian N => f (realDiagonal A)) :=
    hf.comp_measurable (measurable_realDiagonal N)
  have hmU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  have hμf : (∫ A, f (realDiagonal (conjugate U A)) ∂μ) = ∫ A, f (realDiagonal A) ∂μ := by
    rw [← integral_map hmU.aemeasurable htest.aestronglyMeasurable, hμ U]
  have hνf : (∫ A, f (realDiagonal (conjugate U A)) ∂ν) = ∫ A, f (realDiagonal A) ∂ν := by
    rw [← integral_map hmU.aemeasurable htest.aestronglyMeasurable, hν U]
  have hdiag : (∫ A, f (realDiagonal A) ∂μ) = ∫ A, f (realDiagonal A) ∂ν := by
    rw [← integral_map (measurable_realDiagonal N).aemeasurable hf.aestronglyMeasurable,
      ← integral_map (measurable_realDiagonal N).aemeasurable hf.aestronglyMeasurable, hd]
  have he (A : Hermitian N) : Complex.exp ((L A.val : ℂ) * Complex.I) =
      f (realDiagonal (conjugate U A)) := by
    dsimp [f]
    change Complex.exp ((Lmat A.val : ℂ) * Complex.I) = _
    rw [hw A]
  simp_rw [he]
  exact hμf.trans (hdiag.trans hνf.symm)

end OrbitalBetaRandomEntire.FiniteMatrix
