module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorAlgebra
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Actual independent scalar density laws give the finite product density.
The determinant only appears after the separately checked alternating-test
integral identity. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InterlacingDiffusions

private theorem lintegral_fin_scalarProduct {n : ℕ}
    (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ y, ∏ i, f i (y i) ∂Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ y : ℝ × (Fin n → ℝ), f 0 y.1 * ∏ i : Fin n, f i.succ (y.2 i)
          ∂(μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)) := by
        rw [(measurePreserving_piFinSuccAbove μ 0).symm.lintegral_map_equiv]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ]
      _ = (∫⁻ a, f 0 a ∂μ 0) * ∏ i : Fin n, ∫⁻ a, f i.succ a ∂μ i.succ := by
        rw [lintegral_prod_mul (μ := μ 0)
          (ν := Measure.pi (fun i : Fin n => μ i.succ))
          (g := fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i))
          (hf 0).aemeasurable
          ((Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable),
          ih _ _ (fun i : Fin n => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

/-- The finite product of scalar density measures has exactly the product
density with respect to the actual finite product reference measure. -/
theorem pi_withDensity_scalar {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (d : Fin n → ℝ → ℝ≥0∞) (hd : ∀ i, Measurable (d i))
    [∀ i, SigmaFinite (μ.withDensity (d i))] :
    Measure.pi (fun i => μ.withDensity (d i)) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity (fun y => ∏ i, d i (y i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [lintegral_fin_scalarProduct _ d hd]
  simp only [withDensity_apply _ (hs _)]

/-- Scalar marginal density laws and independence give the actual terminal
product density. This theorem does not assume a product density law. -/
theorem independent_terminal_map_eq_productDensity {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (μ : Measure ℝ) [SigmaFinite μ]
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Measurable (p i))
    (hY : ∀ i, AEMeasurable (fun ω => Y ω i) P)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => Y ω i) P)
    (hmarg : ∀ i, P.map (fun ω => Y ω i) = μ.withDensity (fun a => ENNReal.ofReal (p i a))) :
    P.map Y = (Measure.pi (fun _ : Fin n => μ)).withDensity
      (fun y => ∏ i, ENNReal.ofReal (p i (y i))) := by
  have hprob (i : Fin n) : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p i a))) := by
    rw [← hmarg i]
    exact Measure.isProbabilityMeasure_map_iff (hY i) |>.mpr inferInstance
  have := hprob
  rw [independent_terminal_map_eq_product P Y _ hY hind hmarg]
  exact pi_withDensity_scalar μ _ (fun i => (hp i).ennreal_ofReal)

/-- Integration against an independent actual scalar-density terminal law is
integration against its real product density. -/
theorem independent_terminal_integral_productDensity {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (μ : Measure ℝ) [SigmaFinite μ]
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Measurable (p i))
    (hpos : ∀ i a, 0 ≤ p i a)
    (hY : ∀ i, AEMeasurable (fun ω => Y ω i) P)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => Y ω i) P)
    (hmarg : ∀ i, P.map (fun ω => Y ω i) = μ.withDensity (fun a => ENNReal.ofReal (p i a)))
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω, F (Y ω) ∂P) =
      ∫ y, (∏ i, p i (y i)) * F y ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [← integral_map (AEMeasurable.of_eval hY) hF.aestronglyMeasurable,
    independent_terminal_map_eq_productDensity P Y μ p hp hY hind hmarg]
  have hd : Measurable (fun y : Fin n → ℝ => ∏ i, ENNReal.ofReal (p i (y i))) :=
    Finset.measurable_prod _ (fun i _ => (hp i).ennreal_ofReal.comp (measurable_pi_apply i))
  have hfin : ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ),
      (∏ i, ENNReal.ofReal (p i (y i))) < ∞ :=
    Filter.Eventually.of_forall fun y => ENNReal.prod_lt_top (fun i _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hd hfin]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hpos _ _), smul_eq_mul]

/-- Finite actual scalar density mass supplies real L¹ integrability. -/
theorem integrable_scalarDensity_of_finite (μ : Measure ℝ)
    (p : ℝ → ℝ) (hp : Measurable p) (hpos : ∀ a, 0 ≤ p a)
    [IsFiniteMeasure (μ.withDensity (fun a => ENNReal.ofReal (p a)))] :
    Integrable p μ := by
  have h := (integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
      (integrable_const (μ := μ.withDensity (fun a => ENNReal.ofReal (p a))) (1 : ℝ))
  simpa only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul, mul_one] using h

/-- Bounded tests give every signed permutation term the actual integrability
needed to expand and rearrange the determinant integral. -/
theorem integrable_scalarProduct_chamberTest {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (p : Fin n → ℝ → ℝ)
    (hp : ∀ i, Integrable (p i) μ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ y, ‖f y‖ ≤ B) :
    Integrable (fun y => (∏ i, p i (y i)) * (strictChamber n).indicator f y)
      (Measure.pi (fun _ : Fin n => μ)) := by
  apply (Integrable.fintype_prod hp).mul_bdd
    (hf.indicator (measurableSet_strictChamber n)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    by_cases hy : y ∈ strictChamber n
    · simpa only [indicator_of_mem hy] using hbound y
    · simpa only [indicator_of_notMem hy, norm_zero] using hB

/-- Scalar L¹ rows give an actual integrable determinant on the full product
space, hence also on its strict chamber. -/
theorem integrable_determinantKernel_of_scalar {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (hp : ∀ i, Integrable (p (x i)) μ) :
    Integrable (determinantKernel p x) (Measure.pi (fun _ : Fin n => μ)) := by
  have ht (y : Fin n → ℝ) : determinantKernel p x y =
      (Matrix.of (fun i j => p (x j) (y i))).det := by
    unfold determinantKernel
    rw [← Matrix.det_transpose]
    rfl
  change Integrable (fun y => determinantKernel p x y) _
  simp_rw [ht]
  exact integrable_det_rows_pi (fun _ : Fin n => μ)
    (fun i j => p (x j)) (fun _ j => hp j)

end InterlacingDiffusions
