module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Finite products of nonnegative integrable Lebesgue densities -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace OV

theorem finiteProduct_withDensity {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) (hn : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  have : ∀ i, IsFiniteMeasure ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x))) :=
    fun i => ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hn i))).mp (hf i).hasFiniteIntegral⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hr : (volume : Measure (ι → ℝ)).restrict (Set.pi univ s) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) := by
    change (Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (Set.pi univ s) = _
    exact Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) s
  have hi : Integrable (fun x : ι → ℝ => ∏ i, f i (x i))
      ((volume : Measure (ι → ℝ)).restrict (Set.pi univ s)) := by
    rw [hr]
    exact Integrable.fintype_prod (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hn i (x i)))),
    hr, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict (Filter.Eventually.of_forall (hn i))

end OV
