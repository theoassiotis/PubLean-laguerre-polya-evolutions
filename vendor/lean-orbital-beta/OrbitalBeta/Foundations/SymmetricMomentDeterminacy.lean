module

public import OrbitalBeta.Foundations.SymmetrizedRowMeasure
public import OrbitalBeta.Foundations.ExponentialMomentDeterminacy
public import OrbitalBeta.Foundations.CoherentPolynomialIntegrability

/-! Positive exponential sup-norm moments make homogeneous symmetric moments
determine measures on the weak decreasing chamber. Permutation sums retain
all root multiplicities; no distinctness or bounded support is required. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

lemma linearMap_apply_eq_sum_basis {N : ℕ} (L : StrongDual ℝ (Fin N → ℝ)) (x : Fin N → ℝ) :
    L x = ∑ i, L (Pi.single i 1)*x i := by
  have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem integral_projection_pow_rowPermutationSum {N : ℕ} (μ : Measure (Row N))
    [IsFiniteMeasure μ]
    (hμ : ∃ r : ℝ, 0 < r ∧ Integrable (fun b : Row N => Real.exp (r*‖b.val‖)) μ)
    (L : StrongDual ℝ (Fin N → ℝ)) (n : ℕ) :
    (∫ x, (L x)^n ∂rowPermutationSum μ) =
      ∫ b : Row N, eval b.val (symmetricLinearPower (fun i => L (Pi.single i 1)) n) ∂μ := by
  obtain ⟨r, hr, hri⟩ := hμ
  let v : Fin N → ℝ := fun i => L (Pi.single i 1)
  have hi (e : Equiv.Perm (Fin N)) :
      Integrable (fun b : Row N => (L (b.val ∘ e))^n) μ := by
    have he : Integrable (fun b : Row N => Real.exp (r*‖b.val ∘ e‖)) μ := by
      simpa only [norm_comp_perm] using hri
    have hp := integrable_eval_of_exp_norm (measurable_permutedRow e) hr he
      ((∑ i : Fin N, C (v i)*X i : MvPolynomial (Fin N) ℝ)^n)
    have heq : (fun b : Row N => (L (b.val ∘ e))^n) =
        (fun b : Row N => eval (b.val ∘ e)
          ((∑ i : Fin N, C (v i)*X i : MvPolynomial (Fin N) ℝ)^n)) := by
      funext b
      rw [linearMap_apply_eq_sum_basis L (b.val ∘ e)]
      simp only [map_pow, map_sum, map_mul, eval_C, eval_X, v]
    rw [heq]
    exact hp
  have him (e : Equiv.Perm (Fin N)) :
      Integrable (fun x : Fin N → ℝ => (L x)^n) (μ.map (fun b => b.val ∘ e)) :=
    (integrable_map_measure (by fun_prop) (measurable_permutedRow e).aemeasurable).mpr (hi e)
  rw [rowPermutationSum, integral_finsetSum_measure (fun e _ => him e)]
  have he (e : Equiv.Perm (Fin N)) :
      (∫ x : Fin N → ℝ, (L x)^n ∂μ.map (fun b => b.val ∘ e)) =
        ∫ b : Row N, (L (b.val ∘ e))^n ∂μ :=
    integral_map (measurable_permutedRow e).aemeasurable (L.continuous.pow n).aestronglyMeasurable
  simp_rw [he]
  rw [← integral_finsetSum _ (fun e _ => hi e)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b => by
    change (∑ e : Equiv.Perm (Fin N), (L (b.val ∘ e))^n) =
      eval b.val (symmetricLinearPower (fun i => L (Pi.single i 1)) n)
    rw [eval_symmetricLinearPower]
    apply Finset.sum_congr rfl
    intro e _
    rw [linearMap_apply_eq_sum_basis L (b.val ∘ e)]
    rfl

/-- No inversion premise is present: the hypotheses are actual exponential
moments and equality of all homogeneous symmetric polynomial moments. -/
theorem measure_eq_of_exponential_norm_symmetric_moments {N : ℕ}
    {μ ν : Measure (Row N)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ r : ℝ, 0 < r ∧ Integrable (fun b : Row N => Real.exp (r*‖b.val‖)) μ)
    (hν : ∃ r : ℝ, 0 < r ∧ Integrable (fun b : Row N => Real.exp (r*‖b.val‖)) ν)
    (hm : ∀ (n : ℕ) (p : MvPolynomial (Fin N) ℝ), p.IsHomogeneous n → p.IsSymmetric →
      (∫ b : Row N, eval b.val p ∂μ) = ∫ b : Row N, eval b.val p ∂ν) : μ = ν := by
  apply rowPermutationSum_injective N
  apply measure_eq_of_exponential_norm_projection_moments
  · obtain ⟨r, hr, hi⟩ := hμ
    exact ⟨r, hr, integrable_exp_norm_rowPermutationSum μ r hi⟩
  · obtain ⟨r, hr, hi⟩ := hν
    exact ⟨r, hr, integrable_exp_norm_rowPermutationSum ν r hi⟩
  · intro L n
    rw [integral_projection_pow_rowPermutationSum μ hμ L n,
      integral_projection_pow_rowPermutationSum ν hν L n]
    exact hm n _ (symmetricLinearPower_isHomogeneous _ n) (symmetricLinearPower_isSymmetric _ n)

end OrbitalBeta.Foundations
