module

public import MatrixBougerol.Equation6WeightedForwardEquation
public import MatrixBougerol.RightDerivativeStationarity

/-! Backward-test stationarity for actual equation-(6) kernels. This is an
internal analytic assembly lemma: kernel composition and weighted backward
regularity are explicit remaining inputs, not asserted source theorems. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open scoped MatrixBougerol.HuaPickrellStationaryTestExtension
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.Equation6L2Uniqueness MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.Equation6CompactDynkin MatrixBougerol.Equation6BoundedKernelTestRegularity
open MatrixBougerol.Equation6WeightedForwardEquation MatrixBougerol.Equation6ForwardEquation
open MatrixBougerol.HuaPickrellInfinitesimalInvariance MatrixBougerol.HuaPickrellMatrix
open MatrixBougerol.HuaPickrellStationaryTestExtension MatrixBougerol.RightDerivativeStationarity
namespace MatrixBougerol.HuaPickrellBackwardStationarity

/-- Actual source forward equations and weighted backward test regularity
imply HP stationarity on every compact C² observable. The two analytic inputs
below must be produced for a closed source invariance theorem. -/
theorem compact_test_stationarity_of_weighted_backward_tests
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hXa : ∀ H, StronglyAdapted (naturalFiltration mB) (X H))
    (hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω))
    (hXH : ∀ H t ω, (X H t ω).IsHermitian)
    (hX0 : ∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ))
    (hXI : ∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
      matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0:ℝ) (T:ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
          (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv)
        (X H) (hXa H) (hXc H) r i j T)
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
    (hκ : ∀ t, IsMarkovKernel (κ t))
    (hκmap : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (X H t ω)))
    (hs : (-1/2:ℝ) < s.re)
    (hCK : ∀ (f : HermitianMatrix N → ℝ) (_hf : ContDiff ℝ 2 f)
      (_hc : HasCompactSupport f) (t h : ℝ≥0) (H : HermitianMatrix N),
      (∫ y, f y ∂κ (t+h) H) = ∫ y, (∫ z, f z ∂κ t y) ∂κ h H)
    (hBackward : ∀ (f : HermitianMatrix N → ℝ) (_hf : ContDiff ℝ 2 f)
      (_hc : HasCompactSupport f) (t : ℝ≥0),
      ContDiff ℝ 2 (fun H => ∫ y, f y ∂κ t H) ∧
      ∃ C1 C2 : ℝ,
        (∀ H, (1+‖H‖)^2*‖fderiv ℝ (fun K => ∫ y, f y ∂κ t K) H‖ ≤ C1) ∧
        (∀ H, (1+‖H‖)^2*‖fderiv ℝ (fderiv ℝ (fun K => ∫ y, f y ∂κ t K)) H‖ ≤ C2))
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∀ t, (∫ H, f H ∂(matrixMeasure s N hs).bind (κ t)) =
      ∫ H, f H ∂matrixMeasure s N hs := by
  let := hκ
  let π := matrixMeasure s N hs
  let ℱ := naturalFiltration mB
  have hκ0 H : κ 0 H = Measure.dirac H := by
    rw [hκmap]
    have he : (fun ω => hermitianProjectionState (X H 0 ω)) =ᵐ[P] fun _ => H :=
      (hX0 H).mono fun ω h => by
        change hermitianProjectionState (X H 0 ω) = H
        rw [h,hermitianProjectionState_eq]
    rw [Measure.map_congr he]
    simp
  have hMix (g : HermitianMatrix N → ℝ) (hg : Continuous g)
      (D : ℝ≥0) (hD : ∀ H, ‖g H‖ ≤ (D : ℝ)) :
      Continuous (fun t => ∫ y, g y ∂π.bind (κ t)) := by
    have hReg := bounded_kernel_test_regular ℱ X hXa hXc κ hκmap g hg D hD
    have hCont := bounded_process_expectation_continuous
      (P := π) (fun t H => ∫ y, g y ∂κ t H)
      (fun t => (hg.measurable.stronglyMeasurable.integral_kernel (κ := κ t)).aestronglyMeasurable)
      (Eventually.of_forall hReg.2.1) D (Eventually.of_forall fun H t => hReg.2.2 t H)
    have he : (fun t => ∫ y, g y ∂π.bind (κ t)) =
        (fun t => ∫ H, ∫ y, g y ∂κ t H ∂π) :=
      funext fun t => integral_bind_bounded (κ t) π g hg D hD
    rw [he]
    exact hCont
  have hZero (g : HermitianMatrix N → ℝ) (hg : Continuous g)
      (D : ℝ≥0) (hD : ∀ H, ‖g H‖ ≤ (D : ℝ)) :
      (∫ y, g y ∂π.bind (κ 0)) = ∫ y, g y ∂π := by
    rw [integral_bind_bounded (κ 0) π g hg D hD]
    simp_rw [hκ0,integral_dirac]
  obtain ⟨Cf,hCf⟩ := hc.exists_bound_of_continuous hf.continuous
  let A : ℝ≥0 := ⟨max Cf 0,le_max_right _ _⟩
  have hA H : ‖f H‖ ≤ (A : ℝ) := (hCf H).trans (le_max_left _ _)
  let g := fun t H => ∫ y, f y ∂κ t H
  have hgBound t H : ‖g t H‖ ≤ (A : ℝ) := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := κ t H) (f := f) (Eventually.of_forall hA)
  let J := fun t => ∫ y, f y ∂π.bind (κ t)
  let D := fun t r => ∫ y, noiseGenerator s (g t) y ∂π.bind (κ r)
  have hJ : Continuous J := hMix f hf.continuous A hA
  have hDcont t : ContinuousAt (D t) 0 := by
    obtain ⟨hgt,C1,C2,hd,hdd⟩ := hBackward f hf hc t
    obtain ⟨C,hC⟩ := weighted_noise_generator_bounded s N (g t) hgt C1 C2 hd hdd
    exact (hMix _ (continuous_noiseGenerator s (g t) hgt) C hC).continuousAt
  have hD0 t : D t 0 = 0 := by
    obtain ⟨hgt,C1,C2,hd,hdd⟩ := hBackward f hf hc t
    obtain ⟨C,hC⟩ := weighted_noise_generator_bounded s N (g t) hgt C1 C2 hd hdd
    dsimp only [D]
    rw [hZero _ (continuous_noiseGenerator s (g t) hgt) C hC]
    simp_rw [noiseGenerator_eq_generator]
    exact (weighted_derivative_infinitesimal_stationarity s N hs (g t) hgt C1 C2 hd hdd).2
  have hInc t h : J (t+h)-J t = ∫ r in Ioc (0:ℝ) (h:ℝ), D t r.toNNReal := by
    obtain ⟨hgt,C1,C2,hd,hdd⟩ := hBackward f hf hc t
    have hForward := actual_kernel_weighted_forward_equation B hB mB hpath s X hXa hXc
      hXH hX0 hXI κ hκ hκmap π (g t) hgt A (hgBound t) C1 C2 hd hdd h
    have hL : (∫ y, g t y ∂π.bind (κ h)) = J (t+h) := by
      rw [integral_bind_bounded (κ h) π (g t) hgt.continuous A (hgBound t)]
      dsimp only [J]
      rw [integral_bind_bounded (κ (t+h)) π f hf.continuous A hA]
      exact integral_congr_ae (Eventually.of_forall fun H => (hCK f hf hc t h H).symm)
    have hR : (∫ y, g t y ∂π) = J t :=
      (integral_bind_bounded (κ t) π f hf.continuous A hA).symm
    rw [hL,hR] at hForward
    change J (t+h) = J t + ∫ r in Ioc (0:ℝ) (h:ℝ), D t r.toNNReal at hForward
    linarith only [hForward]
  have hConst := constant_of_nnreal_integral_increments J D hJ hDcont hD0 hInc
  intro t
  exact (hConst t).trans (hZero f hf.continuous A hA)

end MatrixBougerol.HuaPickrellBackwardStationarity
