module

public import OrbitalBeta.Foundations.SymmetricDunklTaylorPolynomial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual termwise integration of the symmetric Dunkl Taylor series under
a finite measure and an almost-everywhere bounded measurable argument. The
factorial majorant is supplied by the constructed Taylor coefficients. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace α]

theorem hasSum_integral_symmetricDunklHomogeneousTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (μ : Measure α) [IsFiniteMeasure μ]
    (z : α → σ → ℂ) (hz : Measurable z) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ᵐ x ∂μ, ∀ i, ‖z x i‖ ≤ R) :
    HasSum (fun n => ∫ x, aeval (z x) (symmetricDunklHomogeneousTaylor κ hκ a n) ∂μ)
      (∫ x, symmetricDunklTaylorSum κ hκ a (z x) ∂μ) := by
  let c : ℂ := (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹
  let B : Equiv.Perm σ → ℕ → ℝ := fun e n =>
    (((2 : ℝ)^Fintype.card σ)*spectralSize (a ∘ e)*R)^n/(n.factorial : ℝ)
  have hs : Summable (fun n => ‖c‖ * ∑ e : Equiv.Perm σ, B e n) := by
    apply Summable.mul_left
    exact (hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm σ)))
      (fun e _ => (Real.summable_pow_div_factorial
        (((2 : ℝ)^Fintype.card σ)*spectralSize (a ∘ e)*R)).hasSum)).summable
  apply hasSum_integral_of_dominated_convergence
    (fun n _ => ‖c‖ * ∑ e : Equiv.Perm σ, B e n)
  · intro n
    change AEStronglyMeasurable
      ((fun w : σ → ℂ => eval₂ (algebraMap ℝ ℂ) w
        (symmetricDunklHomogeneousTaylor κ hκ a n)) ∘ z) μ
    exact ((differentiable_eval₂_complex _).continuous.measurable.comp hz).aestronglyMeasurable
  · intro n
    filter_upwards [hbound] with x hx
    rw [aeval_symmetricDunklHomogeneousTaylor]
    calc
      _ = ‖c‖ * ‖∑ e : Equiv.Perm σ, dunklHomogeneousTaylorEval κ hκ (a ∘ e) n (z x)‖ := norm_mul _ _
      _ ≤ ‖c‖ * ∑ e : Equiv.Perm σ, ‖dunklHomogeneousTaylorEval κ hκ (a ∘ e) n (z x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖c‖ * ∑ e : Equiv.Perm σ, B e n := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.sum_le_sum (fun e _ => norm_dunklHomogeneousTaylorEval_le κ hκ (a ∘ e) n R hR (z x) hx)
  · exact Filter.Eventually.of_forall (fun _ => hs)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall
      (fun x => hasSum_aeval_symmetricDunklHomogeneousTaylor κ hκ a (z x))

end OrbitalBeta.Foundations
