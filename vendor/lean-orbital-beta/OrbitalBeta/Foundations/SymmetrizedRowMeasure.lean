module

public import OrbitalBeta.Foundations.DixonAndersonDensity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! A finite permutation SUM of an ordered-row measure. No normalization is
needed: ordinary Fourier uniqueness applies to finite measures. Recovering
coefficient coordinates retains weak ordering and all multiplicities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MvPolynomial
open scoped BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

/-- Ambient finite measure obtained by summing all permuted ordered rows. -/
def rowPermutationSum {N : ℕ} (μ : Measure (Row N)) : Measure (Fin N → ℝ) :=
  ∑ e : Equiv.Perm (Fin N), μ.map (fun b => b.val ∘ e)

lemma measurable_permutedRow {N : ℕ} (e : Equiv.Perm (Fin N)) :
    Measurable (fun b : Row N => b.val ∘ e) :=
  Measurable.of_eval fun i => (measurable_pi_apply (e i)).comp measurable_subtype_coe

instance {N : ℕ} (μ : Measure (Row N)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (rowPermutationSum μ) := by unfold rowPermutationSum; infer_instance

lemma norm_comp_perm {N : ℕ} (x : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    ‖x ∘ e‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (e i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x ∘ e))).mpr
    intro i
    simpa only [Function.comp_apply, e.apply_symm_apply] using norm_le_pi_norm (x ∘ e) (e.symm i)

lemma integrable_exp_norm_rowPermutationSum {N : ℕ} (μ : Measure (Row N)) (r : ℝ)
    (h : Integrable (fun b : Row N => Real.exp (r*‖b.val‖)) μ) :
    Integrable (fun x : Fin N → ℝ => Real.exp (r*‖x‖)) (rowPermutationSum μ) := by
  unfold rowPermutationSum
  apply integrable_finsetSum_measure.mpr
  intro e _
  apply (integrable_map_measure (by fun_prop) (measurable_permutedRow e).aemeasurable).mpr
  change Integrable (fun b : Row N => Real.exp (r*‖b.val ∘ e‖)) μ
  simpa only [norm_comp_perm] using h

lemma rawRowCoefficients_comp_perm {N : ℕ} (x : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    rawRowCoefficients (x ∘ e) = rawRowCoefficients x := by
  unfold rawRowCoefficients
  apply congrArg (fun p : Polynomial ℝ => fun k : ℕ => p.coeff k)
  exact Equiv.prod_comp e (fun i => Polynomial.X - Polynomial.C (x i))

lemma rawRowCoefficients_row {N : ℕ} (b : Row N) :
    rawRowCoefficients b.val = rowCoefficients b := rfl

lemma map_rawRowCoefficients_rowPermutationSum {N : ℕ} (μ : Measure (Row N)) :
    (rowPermutationSum μ).map rawRowCoefficients =
      (Fintype.card (Equiv.Perm (Fin N))) • μ.map rowCoefficients := by
  unfold rowPermutationSum
  rw [show (Measure.map rawRowCoefficients) =
    Measure.mapₗ rawRowCoefficients from by funext ρ; exact
      (Measure.mapₗ_apply_of_measurable (continuous_rawRowCoefficients N).measurable ρ).symm,
    map_sum]
  have he (e : Equiv.Perm (Fin N)) :
      (μ.map (fun b => b.val ∘ e)).map rawRowCoefficients = μ.map rowCoefficients := by
    rw [Measure.map_map (continuous_rawRowCoefficients N).measurable (measurable_permutedRow e)]
    congr 1
    funext b
    exact rawRowCoefficients_comp_perm b.val e
  simp_rw [Measure.mapₗ_apply_of_measurable (continuous_rawRowCoefficients N).measurable, he]
  simp only [Finset.sum_const, Finset.card_univ]

/-- The finite permutation sum loses no information about an ordered row law. -/
theorem rowPermutationSum_injective (N : ℕ) :
    Function.Injective (@rowPermutationSum N) := by
  intro μ ν h
  apply map_rowCoefficients_injective N
  have hh := congrArg (fun ρ : Measure (Fin N → ℝ) => ρ.map rawRowCoefficients) h
  rw [map_rawRowCoefficients_rowPermutationSum, map_rawRowCoefficients_rowPermutationSum] at hh
  have hc : 0 < Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_pos
  ext E hE
  have he := congrArg (fun ρ : Measure (ℕ → ℝ) => ρ E) hh
  simp only [Measure.smul_apply, nsmul_eq_mul] at he
  have hc0 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hc_top : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ ∞ := by simp
  exact (ENNReal.mul_right_inj hc0 hc_top).mp he

/-- The unnormalized symmetric sum of a homogeneous linear-power polynomial. -/
def symmetricLinearPower {N : ℕ} (v : Fin N → ℝ) (n : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ e : Equiv.Perm (Fin N), rename e ((∑ i, C (v i)*X i)^n)

lemma symmetricLinearPower_isSymmetric {N : ℕ} (v : Fin N → ℝ) (n : ℕ) :
    (symmetricLinearPower v n).IsSymmetric := by
  intro r
  simp only [symmetricLinearPower, map_sum, rename_rename]
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun e : Equiv.Perm (Fin N) =>
      rename e ((∑ i, C (v i)*X i)^n))

lemma symmetricLinearPower_isHomogeneous {N : ℕ} (v : Fin N → ℝ) (n : ℕ) :
    (symmetricLinearPower v n).IsHomogeneous n := by
  have hh : ((∑ i : Fin N, C (v i)*X i : MvPolynomial (Fin N) ℝ)^n).IsHomogeneous n := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ 1 (fun i _ =>
      (isHomogeneous_X ℝ i).C_mul (v i))).pow n
  exact IsHomogeneous.sum Finset.univ _ _ (fun _ _ => hh.rename_isHomogeneous)

lemma eval_symmetricLinearPower {N : ℕ} (v x : Fin N → ℝ) (n : ℕ) :
    eval x (symmetricLinearPower v n) =
      ∑ e : Equiv.Perm (Fin N), (∑ i, v i*x (e i))^n := by
  simp [symmetricLinearPower]

end OrbitalBeta.Foundations
