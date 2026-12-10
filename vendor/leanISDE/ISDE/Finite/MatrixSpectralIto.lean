import ISDE.Finite.MatrixSpectralCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The local Itô equation for ordered eigenvalues of the actual matrix
solution, on path prefixes that stay in a simple-spectrum neighborhood. -/

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- A locally C² matrix test has a compactly supported C² extension
agreeing near every point of a compact subset of the simple-spectrum locus. -/
theorem exists_contDiff_cutoff_on_matrixSimple {N : ℕ} {K : Set (MatrixCoordinates N)}
    (hK : IsCompact K) (hKs : ∀ z ∈ K, StrictAnti (fun i => matrixCoordinateEigenvalue i z))
    (F : MatrixCoordinates N → ℝ)
    (hF : ∀ z, StrictAnti (fun i => matrixCoordinateEigenvalue i z) → ContDiffAt ℝ 2 F z) :
    ∃ f : MatrixCoordinates N → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ z ∈ K, f =ᶠ[𝓝 z] F := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (id : MatrixCoordinates N → MatrixCoordinates N) K)
  let U : Set (MatrixCoordinates N) :=
    {z | StrictAnti (fun i => matrixCoordinateEigenvalue i z)} ∩ Metric.ball 0 (R + 1)
  have hU : IsOpen U := isOpen_matrixCoordinateSimple.inter Metric.isOpen_ball
  have hKU : K ⊆ U := by
    intro z hz
    refine ⟨hKs z hz, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hR z hz).trans_lt (lt_add_one R)
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hWo, hKW, hWV⟩ := hK.exists_isOpen_closure_subset (hVo.mem_nhdsSet.mpr hKV)
  obtain ⟨ψ, hψc, _, hψsupp, hψone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hVo (isClosed_closure (s := W)) hWV
  let f (z : MatrixCoordinates N) := ψ z * F z
  have hψtop : tsupport ψ = closure V := by
    change closure (Function.support ψ) = closure V
    rw [hψsupp]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ closure V
    · exact hψc.contDiffAt.mul (hF z (hVU hz).1)
    · have hzero : ψ =ᶠ[𝓝 z] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp (hψtop ▸ hz)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [f, hy, zero_mul]
  · have hfS : tsupport f ⊆ tsupport ψ := tsupport_mul_subset_left
    apply (isCompact_closedBall (0 : MatrixCoordinates N) (R + 1)).of_isClosed_subset isClosed_closure
    intro z hz
    have hVz : z ∈ closure V := hψtop ▸ (hfS hz)
    exact Metric.ball_subset_closedBall (hVU hVz).2
  · intro z hz
    filter_upwards [hWo.mem_nhds (hKW hz)] with y hy
    simp only [f, (hψone y).mp (subset_closure hy), one_mul]

private theorem exists_spectralCutoff {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (fun i => matrixCoordinateEigenvalue i z)) :
    ∃ U : Set (MatrixCoordinates N), IsOpen U ∧ z ∈ U ∧
      (∀ y ∈ U, StrictAnti (fun i => matrixCoordinateEigenvalue i y)) ∧
      ∃ g : Fin N → MatrixCoordinates N → ℝ,
        (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, EqOn (g i) (matrixCoordinateEigenvalue i) U) := by
  let S := {z : MatrixCoordinates N | StrictAnti (fun i => matrixCoordinateEigenvalue i z)}
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp
    (isOpen_matrixCoordinateSimple.mem_nhds (show z ∈ S from hz))
  let b : ContDiffBump z :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let U := ball z (r / 4)
  have hts : tsupport (b : MatrixCoordinates N → ℝ) ⊆ S := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hrS
  have hUS : U ⊆ S := (ball_subset_ball (by linarith : r / 4 ≤ r)).trans hrS
  let g := fun (i : Fin N) y => b y * matrixCoordinateEigenvalue i y
  refine ⟨U, isOpen_ball, mem_ball_self (by positivity), hUS, g, ?_, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ S
    · exact b.contDiff.contDiffAt.mul ((contDiffAt_matrixCoordinateEigenvalue y hy i).of_le (by simp))
    · have hb : (b : MatrixCoordinates N → ℝ) =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hy' => hy (hts hy')
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [hb] with w hw
      simp [g, hw]
  · intro i y hy
    have hb : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [g, hb]

theorem coordinateTest_congr_eventuallyEq {N : ℕ} (η : ℝ)
    (z : MatrixCoordinates N) {f g : MatrixCoordinates N → ℝ} (h : f =ᶠ[𝓝 z] g) :
    (∀ u, matrixCoordinateTestNoise f z u = matrixCoordinateTestNoise g z u) ∧
      matrixCoordinateTestGenerator η f z = matrixCoordinateTestGenerator η g z := by
  have h₁ := h.fderiv_eq (𝕜 := ℝ)
  have h₂ : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g :=
    h.eventuallyEq_nhds.mono fun _ h' => h'.fderiv_eq
  exact ⟨fun u => by simp only [matrixCoordinateTestNoise, h₁],
    by simp only [matrixCoordinateTestGenerator, h₁, h₂.fderiv_eq (𝕜 := ℝ)]⟩

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1000000 in
/-- On a neighborhood of a simple start, the actual eigenvalues satisfy the
matrix Itô formula simultaneously on all prefixes staying in the
neighborhood. The globally C² tests give the actual local integrals, and
their integrands agree throughout that neighborhood with the eigenvalue
noise coefficients. -/
theorem MatrixSDESolution.local_spectralIto
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X : MatrixSDESolution D η H₀)
    (hH₀ : StrictAnti (orderedHermitianEigenvalues H₀)) :
    ∃ U : Set (MatrixCoordinates N), IsOpen U ∧ matrixCoordinates N H₀ ∈ U ∧
      (∀ z ∈ U, StrictAnti (fun i => matrixCoordinateEigenvalue i z)) ∧
      ∃ g : Fin N → MatrixCoordinates N → ℝ, ∃ hg : ∀ i, ContDiff ℝ 2 (g i),
        (∀ i, EqOn (g i) (matrixCoordinateEigenvalue i) U) ∧
        (∀ z ∈ U, ∀ i u, matrixCoordinateTestNoise (g i) z u =
          spectralNoise ((matrixCoordinates N).symm z) i (matrixDriver N u)) ∧
        ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∀ t ≤ T, X.X t w ∈ U) → ∀ i,
          orderedHermitianEigenvalues (X.matrix T w) i - orderedHermitianEigenvalues H₀ i =
            (∑ u : MatrixDriverIndex N,
              continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
                (fun t w' => matrixCoordinateTestNoise (g i) (X.X t w') u)
                (fun t => (continuous_matrixCoordinateTestNoise (g i) (hg i) u).comp_stronglyMeasurable
                  (X.adapted t))
                (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise (g i) (hg i) u).comp hc)
                T w) +
              ∫ r in Ioc (0 : ℝ) (T : ℝ),
                unscaledInteractingDrift η (orderedHermitianEigenvalues (X.matrix r.toNNReal w)) i := by
  have hz : StrictAnti (fun i => matrixCoordinateEigenvalue i (matrixCoordinates N H₀)) := by
    simpa only [matrixCoordinateEigenvalue, ContinuousLinearEquiv.symm_apply_apply] using hH₀
  obtain ⟨U, hU, hzU, hUs, g, hg, heq⟩ := exists_spectralCutoff (matrixCoordinates N H₀) hz
  have hNoise (z : MatrixCoordinates N) (hz : z ∈ U) (i : Fin N) (u : MatrixDriverIndex N) :
      matrixCoordinateTestNoise (g i) z u =
        spectralNoise ((matrixCoordinates N).symm z) i (matrixDriver N u) := by
    have hloc : g i =ᶠ[𝓝 z] matrixCoordinateEigenvalue i :=
      Filter.mem_of_superset (hU.mem_nhds hz) (heq i)
    exact ((coordinateTest_congr_eventuallyEq η z hloc).1 u).trans
      (coordinateTestNoise_eigenvalue z (hUs z hz) i u)
  have hGen (z : MatrixCoordinates N) (hz : z ∈ U) (i : Fin N) :
      matrixCoordinateTestGenerator η (g i) z =
        unscaledInteractingDrift η (fun k => matrixCoordinateEigenvalue k z) i := by
    have hloc : g i =ᶠ[𝓝 z] matrixCoordinateEigenvalue i :=
      Filter.mem_of_superset (hU.mem_nhds hz) (heq i)
    exact (coordinateTest_congr_eventuallyEq η z hloc).2.trans
      (coordinateTestGenerator_eigenvalue η z (hUs z hz) i)
  refine ⟨U, hU, hzU, hUs, g, hg, heq, hNoise, ?_⟩
  filter_upwards [X.initial, ae_all_iff.mpr (fun i => X.ito_C2 (g i) (hg i))] with w hw hit
  intro T hstay i
  have h := hit i T
  change X.X 0 w = matrixCoordinates N H₀ at hw
  rw [heq i (hstay T le_rfl), hw, heq i hzU] at h
  simp only [matrixCoordinateEigenvalue, ContinuousLinearEquiv.symm_apply_apply] at h
  change _ = _ + ∫ r in Ioc (0:ℝ) (T:ℝ), unscaledInteractingDrift η
    (fun k => matrixCoordinateEigenvalue k (X.X r.toNNReal w)) i
  have hint :
      (∫ r in Ioc (0:ℝ) (T:ℝ), matrixCoordinateTestGenerator η (g i) (X.X r.toNNReal w)) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), unscaledInteractingDrift η
        (fun k => matrixCoordinateEigenvalue k (X.X r.toNNReal w)) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1.le]
      exact hr.2
    exact hGen _ (hstay _ hrt) i
  rw [hint] at h
  exact h

end ISDE.Finite
