module

public import LaguerrePolyaEvolutions.SignedSizeJetTest
public import LaguerrePolyaEvolutions.SignedTraceSquareIto

/-! The size bracket (27) of arXiv:2611.08073v1 from the compensated
zero-jet products and the polynomial expressing size in the first two jets. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

private theorem stopped_itoDensity_eq {Ω : Type} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) :
    itoDensity signedSizeJetTest (signedJetStoppedState X n) (signedJetStoppedDrift a b X n)
      (signedJetStoppedCovariance X n) =
    signedStoppedDensity X n (signedSizeDrift a b) := by
  funext t ω
  rw [signedStoppedDensity_apply]
  by_cases h : 0 < signedEvaluationExit X n ω ∧ t ≤ signedEvaluationExit X n ω
  · have hx : signedJetStoppedState X n t ω = fun i => signedJetValue (X ω t) i := by
      funext i
      simp [signedJetStoppedState, signedStoppedEvaluationPath_apply_of_pos X n ω t h.1,
        min_eq_left h.2]
    simp only [ite_eq_left h, itoDensity, hx, signedJetStoppedDrift,
      signedJetStoppedCovariance, signedStoppedDensity_apply, signedSizeJetTest_generator]
  · simp [itoDensity, itoGenerator, signedJetStoppedDrift,
      signedJetStoppedCovariance, signedStoppedDensity_apply, h]

private theorem stopped_itoSquareDensity_eq {Ω : Type} (X : Ω → Path E) (n : ℕ) :
    itoSquareDensity signedSizeJetTest (signedJetStoppedState X n)
      (signedJetStoppedCovariance X n) =
    signedStoppedDensity X n (fun g => (signedSizeCovarianceCoefficient g).re) := by
  funext t ω
  rw [signedStoppedDensity_apply]
  by_cases h : 0 < signedEvaluationExit X n ω ∧ t ≤ signedEvaluationExit X n ω
  · have hx : signedJetStoppedState X n t ω = fun i => signedJetValue (X ω t) i := by
      funext i
      simp [signedJetStoppedState, signedStoppedEvaluationPath_apply_of_pos X n ω t h.1,
        min_eq_left h.2]
    simp only [ite_eq_left h, itoSquareDensity, hx, signedJetStoppedCovariance,
      signedStoppedDensity_apply]
    exact signedSizeJetTest_squareDensity (X ω t)
  · simp [itoSquareDensity, signedJetStoppedCovariance, signedStoppedDensity_apply, h]

private theorem stopped_itoResidual_eq {Ω : Type} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (t : Time) (ω : Ω) :
    itoResidual signedSizeJetTest (signedJetStoppedState X n) (signedJetStoppedDrift a b X n)
      (signedJetStoppedCovariance X n) t ω =
    signedSizeResidual a b X (min t (signedEvaluationExit X n ω)) ω := by
  rw [itoResidual, stopped_itoDensity_eq, primitive_signedStoppedDensity]
  have hvalue (s : Time) :
      signedSizeJetTest (signedJetStoppedState X n s ω) =
        signedSize (signedStoppedEvaluationPath X n ω s) :=
    signedSizeJetTest_value (signedStoppedEvaluationPath X n ω s)
  simp only [hvalue, signedSizeResidual]
  by_cases h : 0 < signedEvaluationExit X n ω
  · simp only [signedStoppedEvaluationPath_apply_of_pos X n ω _ h, zero_min]
  · have h₀ : signedEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [signedStoppedEvaluationPath_apply_of_not_pos X n ω _ h, h₀]

private theorem stopped_sizeSquareResidual_martingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    Martingale (stoppedProcess (signedSizeSquareResidual a b X)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time))) F (P : Measure Ω) := by
  obtain ⟨K, hK, hKc, hIto⟩ := signedJetStopped_boundedItoData hX n
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    contDiff_signedSizeJetTest.continuous.continuousOn
  obtain ⟨_, C, hC⟩ := hIto.density_progressive_bounded hK contDiff_signedSizeJetTest
  rw [stopped_itoDensity_eq] at hC
  have hB (t : Time) (ω : Ω) :
      ‖itoResidual signedSizeJetTest (signedJetStoppedState X n) (signedJetStoppedDrift a b X n)
        (signedJetStoppedCovariance X n) t ω‖ ≤ (D + D) + max C 0 * n := by
    rw [itoResidual, stopped_itoDensity_eq]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hD _ (hIto.state_mem t ω)) (hD _ (hIto.state_mem 0 ω))))
      (norm_primitive_signedStoppedDensity_le X n (signedSizeDrift a b) (le_max_right _ _)
        (fun s p => (hC s p).trans (le_max_left _ _)) t ω))
  have hM := hIto.itoResidual_square_martingale hK hKc contDiff_signedSizeJetTest hB
  convert hM using 1
  funext t ω
  rw [stopped_itoResidual_eq, stopped_itoSquareDensity_eq, primitive_signedStoppedDensity]
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe, signedSizeSquareResidual]

/-- The bracket of the size martingale is (27) on the original filtration,
using the same exhaustion as the signed reciprocal Itô calculation. -/
theorem signedSizeSquareResidual_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (signedSizeSquareResidual a b X) := by
  refine ⟨fun n ω => signedEvaluationExit X n ω, isStoppingTime_signedEvaluationExit hX,
    ae_of_all _ (fun ω => ?_), stopped_sizeSquareResidual_martingale hX⟩
  obtain ⟨hmono, hEx⟩ := signedEvaluationExit_exhausts X ω
  exact ⟨fun i j hij => WithTop.coe_le_coe.mpr (hmono hij), fun i =>
    (hEx (i : Time)).mono (fun _ hn => WithTop.coe_le_coe.mpr hn)⟩

/-- The exact signed size drift and bracket (26)–(27) follow from the signed
weak martingale problem. -/
theorem signedSizeCharacteristics_of_weakSolution {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    SignedSizeCharacteristics P F a b X := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, signedSizeResidual_isLocalMartingale hX,
    signedSizeSquareResidual_isLocalMartingale hX, ae_of_all _ fun ω t => ?_⟩
  exact (continuous_signedSizeCovarianceCoefficient_re.comp
    ((X ω).continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)

end LaguerrePolyaEvolutions
