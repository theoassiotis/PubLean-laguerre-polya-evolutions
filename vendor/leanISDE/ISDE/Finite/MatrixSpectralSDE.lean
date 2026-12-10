import ISDE.Finite.MatrixSpectralNoncollision
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The matrix eigenvalue Itô equation on the full time axis for simple
initial rows, obtained by gluing compact spectral cutoffs. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}

theorem measurable_coordinateTestNoise_eigenvalue (i : Fin N) (u : MatrixDriverIndex N) :
    Measurable (fun z => matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) z u) := by
  let E := MatrixCoordinates N
  have hc : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.measurable.comp (((measurable_fderiv ℝ (matrixCoordinateEigenvalue i))).prodMk
    (continuous_pi fun k => continuous_noiseCoordinate k u).measurable)

theorem continuousAt_coordinateTestNoise_eigenvalue (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) (i : Fin N) (u : MatrixDriverIndex N) :
    ContinuousAt (fun v => matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) v u) z := by
  have hd := contDiffAt_matrixCoordinateEigenvalue z hz i
  have hc := (hd.fderiv_right (m := 0) (by simp)).continuousAt
  exact hc.clm_apply (continuous_pi fun k => continuous_noiseCoordinate k u).continuousAt

/-- The original-driver coefficient in the spectral SDE at the actual matrix. -/
noncomputable def MatrixSDESolution.eigenvalueNoise
    (X : MatrixSDESolution D η H₀) (i : Fin N) (u : MatrixDriverIndex N) (t : ℝ≥0) (w : Ω) : ℝ :=
  matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) (X.X t w) u

theorem MatrixSDESolution.eigenvalueNoise_adapted
    (X : MatrixSDESolution D η H₀) (i : Fin N) (u : MatrixDriverIndex N) :
    StronglyAdapted D.filtration (X.eigenvalueNoise i u) := fun t =>
  ((measurable_coordinateTestNoise_eigenvalue i u).comp (X.adapted t).measurable).stronglyMeasurable

theorem MatrixSDESolution.eigenvalueNoise_continuous (X : MatrixSDESolution D η H₀)
    (hH₀ : StrictAnti (orderedHermitianEigenvalues H₀)) (i : Fin N) (u : MatrixDriverIndex N) :
    ∀ᵐ w ∂P, Continuous (fun t => X.eigenvalueNoise i u t w) := by
  filter_upwards [X.continuous, X.ae_strict_orderedHermitianEigenvalues hH₀] with w hc hs
  apply continuous_iff_continuousAt.mpr
  intro t
  let Y := fun s => X.X s w
  change ContinuousAt ((fun z => matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) z u) ∘ Y) t
  exact ContinuousAt.comp (f := Y) (x := t)
    (continuousAt_coordinateTestNoise_eigenvalue _ (hs t) i u) hc.continuousAt

private def compactSimpleSpectralSet (N n : ℕ) : Set (MatrixCoordinates N) :=
  {z | ‖z‖ ≤ (n:ℝ)} ∩ {z | 1 / ((n:ℝ)+1) ≤ matrixCoordinateVandermonde z}

private theorem isCompact_compactSimpleSpectralSet (N n : ℕ) :
    IsCompact (compactSimpleSpectralSet N n) := by
  let K := compactSimpleSpectralSet N n
  have he : {z : MatrixCoordinates N | ‖z‖ ≤ (n:ℝ)} = Metric.closedBall 0 (n:ℝ) := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  unfold compactSimpleSpectralSet
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_matrixCoordinateVandermonde)

private theorem strict_compactSimpleSpectralSet {n : ℕ} {z : MatrixCoordinates N}
    (hz : z ∈ compactSimpleSpectralSet N n) : StrictAnti (matrixCoordinateSpectrum z) :=
  (matrixCoordinateVandermonde_pos_iff z).mp (lt_of_lt_of_le (by positivity) hz.2)

private theorem compactSimpleSpectralSet_contains_prefix {Y : ℝ≥0 → MatrixCoordinates N}
    (hY : Continuous Y) (hs : ∀ t, StrictAnti (matrixCoordinateSpectrum (Y t))) (T : ℝ≥0) :
    ∃ n : ℕ, ∀ t ≤ T, Y t ∈ compactSimpleSpectralSet N n := by
  obtain ⟨R, hR⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_bound_of_continuousOn hY.continuousOn
  let v := matrixCoordinateVandermonde ∘ Y
  have hv : Continuous v := continuous_matrixCoordinateVandermonde.comp hY
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_isMinOn
    ⟨0, le_rfl, bot_le⟩ hv.continuousOn
  have hv₀ : 0 < v t₀ := (matrixCoordinateVandermonde_pos_iff _).mpr (hs t₀)
  let n : ℕ := ⌈max R (1 / v t₀)⌉₊
  have hnr : R ≤ (n:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hnv : 1 / v t₀ ≤ (n:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  refine ⟨n, fun t ht => ⟨(hR t ⟨bot_le, ht⟩).trans hnr, ?_⟩⟩
  have hLower : 1 / ((n:ℝ)+1) ≤ v t₀ := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    have h := (div_le_iff₀ hv₀).mp hnv
    linarith
  exact hLower.trans (hmin ⟨bot_le, ht⟩)

set_option maxHeartbeats 1600000 in
/-- Every actual matrix solution from a simple spectrum satisfies the
eigenvalue equation at all times with its original matrix Brownian drivers.
The stochastic integrands are those of the uncut spectral derivatives. -/
theorem MatrixSDESolution.eigenvalueSDE_original_drivers
    (X : MatrixSDESolution D η H₀) (hH₀ : StrictAnti (orderedHermitianEigenvalues H₀)) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ i : Fin N,
      orderedHermitianEigenvalues (X.matrix T w) i =
        orderedHermitianEigenvalues H₀ i +
          (∫ r in Ioc (0:ℝ) (T:ℝ),
            unscaledInteractingDrift η (orderedHermitianEigenvalues (X.matrix r.toNNReal w)) i) +
          ∑ u : MatrixDriverIndex N, continuousLocalIto (D.brownian u) D.filtration
            (D.adapted u) (D.independent u) (X.eigenvalueNoise i u)
              (X.eigenvalueNoise_adapted i u) (X.eigenvalueNoise_continuous hH₀ i u) T w := by
  have hCut : ∀ n (i : Fin N), ∃ f : MatrixCoordinates N → ℝ,
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        ∀ z ∈ compactSimpleSpectralSet N n, f =ᶠ[𝓝 z] matrixCoordinateEigenvalue i := fun n i =>
    exists_contDiff_cutoff_on_matrixSimple (isCompact_compactSimpleSpectralSet N n)
      (fun _ hz => strict_compactSimpleSpectralSet hz) (matrixCoordinateEigenvalue i)
        (fun z hz => (contDiffAt_matrixCoordinateEigenvalue z hz i).of_le (by simp))
  choose f hf _ hEq using hCut
  have hSame (n : ℕ) (i : Fin N) (u : MatrixDriverIndex N) :=
    continuousLocalIto_prefix_locality (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun t w => matrixCoordinateTestNoise (f n i) (X.X t w) u)
      (X.eigenvalueNoise i u)
      (fun t => (continuous_matrixCoordinateTestNoise (f n i) (hf n i) u).comp_stronglyMeasurable (X.adapted t))
      (X.eigenvalueNoise_adapted i u)
      (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise (f n i) (hf n i) u).comp hc)
      (X.eigenvalueNoise_continuous hH₀ i u)
  filter_upwards [X.continuous, X.ae_strict_orderedHermitianEigenvalues hH₀, X.initial,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr fun i => X.ito_C2 (f n i) (hf n i)),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => hSame n i u)]
    with w hC hSimple hInit hIto hSame
  intro T i
  obtain ⟨n, hn⟩ := compactSimpleSpectralSet_contains_prefix hC hSimple T
  have h0 : X.X 0 w = matrixCoordinates N H₀ := hInit
  have h := hIto n i T
  have hValue (s : ℝ≥0) (hs : s ≤ T) :
      f n i (X.X s w) = orderedHermitianEigenvalues (X.matrix s w) i :=
    (hEq n i _ (hn s hs)).eq_of_nhds
  have hValue0 : f n i (X.X 0 w) = orderedHermitianEigenvalues H₀ i := by
    rw [hValue 0 bot_le]
    simp [MatrixSDESolution.matrix, h0]
  have hSame' (u : MatrixDriverIndex N) :=
    hSame n i u T (fun s hs => (coordinateTest_congr_eventuallyEq η _ (hEq n i _ (hn s hs))).1 u) T le_rfl
  rw [hValue T le_rfl, hValue0] at h
  simp_rw [hSame'] at h
  have hA :
      (∫ r in Ioc (0:ℝ) (T:ℝ), matrixCoordinateTestGenerator η (f n i) (X.X r.toNNReal w)) =
      ∫ r in Ioc (0:ℝ) (T:ℝ),
        unscaledInteractingDrift η (orderedHermitianEigenvalues (X.matrix r.toNNReal w)) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1.le]
      exact hr.2
    exact ((coordinateTest_congr_eventuallyEq η _ (hEq n i _ (hn _ hrt))).2).trans
      (coordinateTestGenerator_eigenvalue η _ (hSimple r.toNNReal) i)
  rw [hA] at h
  linarith only [h]

end ISDE.Finite
