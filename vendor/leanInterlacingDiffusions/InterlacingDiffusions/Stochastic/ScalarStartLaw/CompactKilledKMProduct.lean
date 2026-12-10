module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorCemetery
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorDensity

/-! Product terminal laws with one literal survival gate on each independent
path. The resulting marginals are finite measures. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- When a joint path law is a finite product, applying a separate
survival gate and terminal observation in each coordinate gives the
product of the individual killed marginal laws. -/
theorem map_restrict_coordinatewise_eq_pi
    {Ω ι E Y : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Y] {P : Measure Ω}
    (W : Ω → ι → E) (hW : Measurable W)
    (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)] (hLaw : Measure.map W P = Measure.pi μ)
    (D : ι → Set E) (hD : ∀ i, MeasurableSet (D i))
    (g : ι → E → Y) (hg : ∀ i, Measurable (g i)) :
    Measure.map (fun ω i => g i (W ω i)) (P.restrict {ω | ∀ i, W ω i ∈ D i}) =
      Measure.pi (fun i => Measure.map (g i) ((μ i).restrict (D i))) := by
  let A := univ.pi D
  let f := fun w : ι → E => fun i => g i (w i)
  have hf : Measurable f := Measurable.of_eval (fun i => (hg i).comp (measurable_pi_apply i))
  have he : {ω | ∀ i, W ω i ∈ D i} = W ⁻¹' A := by ext; simp [A]
  change Measure.map (f ∘ W) (P.restrict _) = _
  rw [he, ← Measure.map_map hf hW, ← Measure.restrict_map hW (MeasurableSet.univ_pi hD),
    hLaw, Measure.restrict_pi_pi]
  exact Measure.pi_map_pi (fun i => (hg i).aemeasurable)

/-- Signed scalar density expansion also applies when independent
coordinates carry strictly subprobability transition laws. -/
theorem integral_alternating_of_killed_scalar_rows
    {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (q : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (q i)]
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i y, 0 ≤ p (x i) y)
    (hpi : ∀ i, Integrable (p (x i)) μ)
    (hq : ∀ i, q i = μ.withDensity (fun y => ENNReal.ofReal (p (x i) y)))
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ y, ‖f y‖ ≤ B) :
    (∫ y, chamberAlternatingExtension f y ∂Measure.pi q) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hqEq : q = fun i => μ.withDensity (fun y => ENNReal.ofReal (p (x i) y)) := funext hq
  have hProd : Measure.pi q =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun y => ∏ i, ENNReal.ofReal (p (x i) (y i))) := by
    have hfin (i : Fin n) : IsFiniteMeasure (μ.withDensity (fun y => ENNReal.ofReal (p (x i) y))) :=
      hq i ▸ inferInstanceAs (IsFiniteMeasure (q i))
    rw [hqEq]
    exact pi_withDensity_scalar μ _ (fun i => (hp i).ennreal_ofReal)
  have hd : Measurable (fun y : Fin n → ℝ => ∏ i, ENNReal.ofReal (p (x i) (y i))) :=
    Finset.measurable_prod _ (fun i _ => (hp i).ennreal_ofReal.comp (measurable_pi_apply i))
  have hfin : ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ),
      (∏ i, ENNReal.ofReal (p (x i) (y i))) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top))
  rw [hProd, integral_withDensity_eq_integral_toReal_smul hd hfin]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hpos _ _), smul_eq_mul]
  exact integral_scalarProduct_mul_chamberAlternatingExtension μ p x f
    (fun σ => integrable_scalarProduct_chamberTest μ (fun i => p (x (σ i)))
      (fun i => hpi (σ i)) f hf B hB hbound)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
