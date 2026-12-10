module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KMExhaustionIntegrals
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMeasure

/-! Passage from the signed compact Karlin–McGregor identities to the
interior lifetime, with no pointwise convergence of density versions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Signed alternating identities survive cofinal exhaustion. Every row of
the final determinant may use any measurable nonnegative L¹ density of its
actual limiting scalar killed law. -/
theorem killedKarlinMcGregor_eq_of_ordered_exhaustion {n : ℕ}
    (νj : ℕ → Measure (Fin n → ℝ)) [∀ j, IsFiniteMeasure (νj j)]
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (qj : ℕ → Fin n → Measure ℝ) [∀ j i, IsFiniteMeasure (qj j i)]
    (q : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (q i)]
    (hνle : ∀ j, νj j ≤ ν) (hν : Tendsto (fun j => νj j univ) atTop (𝓝 (ν univ)))
    (hqle : ∀ j i, qj j i ≤ q i) (hq : ∀ i, Tendsto (fun j => qj j i univ) atTop (𝓝 (q i univ)))
    (hAlt : ∀ j (f : (Fin n → ℝ) → ℝ), Measurable f →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) →
      (∫ y, f y ∂νj j) = ∫ y, chamberAlternatingExtension f y ∂Measure.pi (qj j))
    (m : Measure ℝ) [SigmaFinite m] (x : Fin n → ℝ) (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i y, 0 ≤ p (x i) y)
    (hpi : ∀ i, Integrable (p (x i)) m)
    (hrow : ∀ i, q i = m.withDensity (fun y => ENNReal.ofReal (p (x i) y))) :
    (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)] determinantKernel p x) ∧
    ν = ((Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)).withDensity
      (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  let M := (Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)
  let d := determinantKernel p x
  have hd : Integrable d M := (integrable_determinantKernel_of_scalar m p x hpi).integrableOn
  have h (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
      (∫ y, f y ∂ν) = ∫ y, d y * f y ∂M := by
    obtain ⟨C,hC,hC'⟩ := hb
    have hL := tendsto_integral_of_le_and_mass_convergence hνle hν f hf C hC'
    have hR := tendsto_integral_pi_of_coordinate_le_and_mass_convergence hqle hq
      (chamberAlternatingExtension f) (measurable_chamberAlternatingExtension hf)
      ((n.factorial : ℝ)*C) (norm_chamberAlternatingExtension_le f C hC hC')
    have he : (∫ y, f y ∂ν) = ∫ y, chamberAlternatingExtension f y ∂Measure.pi q :=
      tendsto_nhds_unique hL (hR.congr (fun j => (hAlt j f hf ⟨C,hC,hC'⟩).symm))
    rw [he]
    exact integral_alternating_of_killed_scalar_rows m p x q hp hpos hpi hrow f hf C hC hC'
  exact ⟨ae_nonneg_of_bounded_test_integrals ν M d hd h,
    measure_eq_withDensity_of_bounded_test_integrals ν M d hd h⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
