module

public import MatrixBougerol.Equation6CompactDynkin
public import MatrixBougerol.Equation6TransitionKernel
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Joint measurability of actual compact-test source generator expectations.
This discharges the time/state Fubini measurability obligation without joint
measurability of any selected initial-state/sample solution family. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.Equation6CompactDynkin MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.Equation6L2Uniqueness MatrixBougerol.HuaPickrellInfinitesimalInvariance

namespace MatrixBougerol.Equation6KernelTestRegularity

/-- Actual kernel-map identities and continuous sample paths imply jointly
measurable bounded generator expectations for intrinsic compact C² tests.
No state moments or jointly measurable solution selection is supplied. -/
theorem generator_kernel_test_regular
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ)
    (X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hXa : ∀ H, StronglyAdapted ℱ (X H))
    (hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω))
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
    (hκmap : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (X H t ω)))
    (s : ℂ) (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Measurable (fun p : ℝ≥0 × HermitianMatrix N => ∫ y, noiseGenerator s f y ∂κ p.1 p.2) ∧
    (∀ H, Continuous (fun t => ∫ y, noiseGenerator s f y ∂κ t H)) ∧
    ∃ D : ℝ≥0, ∀ t H, ‖∫ y, noiseGenerator s f y ∂κ t H‖ ≤ (D : ℝ) := by
  obtain ⟨D,hD⟩ := source_generator_bounded s f hf hc
  let G := fun H t ω => noiseGenerator s f (hermitianProjectionState (X H t ω))
  have hGc := continuous_noiseGenerator s f hf
  have hPa H t : StronglyMeasurable (fun ω => hermitianProjectionState (X H t ω)) :=
    (continuous_hermitianProjectionState N).comp_stronglyMeasurable ((hXa H t).mono (ℱ.le t))
  have hmap t H : (∫ y, noiseGenerator s f y ∂κ t H) = ∫ ω, G H t ω ∂P := by
    rw [hκmap]
    exact integral_map (hPa H t).measurable.aemeasurable hGc.measurable.aestronglyMeasurable
  have hcont H : Continuous (fun t => ∫ y, noiseGenerator s f y ∂κ t H) := by
    simp_rw [hmap]
    exact bounded_process_expectation_continuous (G H)
      (fun t => (hGc.comp_stronglyMeasurable (hPa H t)).aestronglyMeasurable)
      ((hXc H).mono fun _ hx => hGc.comp ((continuous_hermitianProjectionState N).comp hx)) D
      (Eventually.of_forall fun ω t => hD _)
  refine ⟨measurable_uncurry_of_continuous_of_measurable hcont (fun t => ?_),hcont,D,?_⟩
  · exact (hGc.measurable.stronglyMeasurable.integral_kernel (κ := κ t)).measurable
  · intro t H
    rw [hmap]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P) (f := G H t)
        (Eventually.of_forall fun ω => hD _)

/-- Actual source kernels with the joint time/state measurability and
uniform bounds needed for finite-time mixture Fubini. No initial-law moments
or joint measurability of a chosen solution family are inputs. -/
theorem exists_equation6_kernels_with_joint_generator_tests
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv
    ∃ X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hXa : ∀ H, StronglyAdapted ℱ (X H),
    ∃ hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω),
      (∀ H t ω, (X H t ω).IsHermitian) ∧
      (∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)) ∧
      (∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
        matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum hB ℱ hBa hind (X H) (hXa H) (hXc H) r i j T) ∧
      ∃ κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N),
        (∀ T, IsMarkovKernel (κ T)) ∧
        (∀ T H, κ T H = P.map (fun ω => hermitianProjectionState (X H T ω))) ∧
        (∀ T, Continuous (fun H => hermitianLawAt (P := P) (X H) T)) ∧
        ∀ (f : HermitianMatrix N → ℝ) (_hf : ContDiff ℝ 2 f) (_hc : HasCompactSupport f),
          Measurable (fun p : ℝ≥0 × HermitianMatrix N => ∫ y, noiseGenerator s f y ∂κ p.1 p.2) ∧
          (∀ H, Continuous (fun t => ∫ y, noiseGenerator s f y ∂κ t H)) ∧
          ∃ D : ℝ≥0, ∀ t H, ‖∫ y, noiseGenerator s f y ∂κ t H‖ ≤ (D : ℝ) := by
  dsimp only
  obtain ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont⟩ :=
    exists_equation6_transition_kernels B hB mB hpath s
  refine ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont,?_⟩
  intro f hf hc
  exact generator_kernel_test_regular (FiniteBrownianFiltration.naturalFiltration mB)
    X hXa hXc κ hκmap s f hf hc

end MatrixBougerol.Equation6KernelTestRegularity
