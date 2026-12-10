module

public import MatrixBougerol.Equation6KernelTestRegularity

/-! Joint time/state measurability and time continuity of bounded continuous
observables under actual equation-(6) kernels. No joint sample selection is used. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.Equation6CompactDynkin MatrixBougerol.Equation6TransitionKernel

namespace MatrixBougerol.Equation6BoundedKernelTestRegularity

/-- Actual kernel-map identities and continuous paths yield jointly measurable,
time-continuous bounded test expectations, including noncompact tests. -/
theorem bounded_kernel_test_regular
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ)
    (X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hXa : ∀ H, StronglyAdapted ℱ (X H))
    (hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω))
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
    (hκmap : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (X H t ω)))
    (g : HermitianMatrix N → ℝ) (hg : Continuous g) (D : ℝ≥0)
    (hD : ∀ H, ‖g H‖ ≤ (D : ℝ)) :
    Measurable (fun p : ℝ≥0 × HermitianMatrix N => ∫ y, g y ∂κ p.1 p.2) ∧
    (∀ H, Continuous (fun t => ∫ y, g y ∂κ t H)) ∧
    (∀ t H, ‖∫ y, g y ∂κ t H‖ ≤ (D : ℝ)) := by
  let G := fun H t ω => g (hermitianProjectionState (X H t ω))
  have hPa H t : StronglyMeasurable (fun ω => hermitianProjectionState (X H t ω)) :=
    (continuous_hermitianProjectionState N).comp_stronglyMeasurable ((hXa H t).mono (ℱ.le t))
  have hmap t H : (∫ y, g y ∂κ t H) = ∫ ω, G H t ω ∂P := by
    rw [hκmap]
    exact integral_map (hPa H t).measurable.aemeasurable hg.measurable.aestronglyMeasurable
  have hcont H : Continuous (fun t => ∫ y, g y ∂κ t H) := by
    simp_rw [hmap]
    exact bounded_process_expectation_continuous (G H)
      (fun t => (hg.comp_stronglyMeasurable (hPa H t)).aestronglyMeasurable)
      ((hXc H).mono fun _ hx => hg.comp ((continuous_hermitianProjectionState N).comp hx)) D
      (Eventually.of_forall fun ω t => hD _)
  refine ⟨measurable_uncurry_of_continuous_of_measurable hcont (fun t => ?_),hcont,?_⟩
  · exact (hg.measurable.stronglyMeasurable.integral_kernel (κ := κ t)).measurable
  · intro t H
    rw [hmap]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P) (f := G H t)
        (Eventually.of_forall fun ω => hD _)

end MatrixBougerol.Equation6BoundedKernelTestRegularity
