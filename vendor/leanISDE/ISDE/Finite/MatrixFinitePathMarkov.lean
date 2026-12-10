import ISDE.Finite.MatrixFinitePaths
import ISDE.Finite.MatrixAffineMarkovProperty
import ISDE.Intertwiners.ContinuousPathMarkov

/-! The canonical finite spectral paths have the physical transition laws. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

set_option maxHeartbeats 400000

local notation "Ωₘ[" n "]" => FaithfulBrownianSpace (Fintype.card (MatrixDriver n))
local notation "Pₘ[" n "]" => faithfulBrownianMeasure (Fintype.card (MatrixDriver n))

/-- Evaluation of the actual path kernel agrees with the physical spectral semigroup. -/
theorem finiteMatrixSpectralPathKernel_time (η : ℝ) (x : WFin N) (t : Time) :
    (finiteMatrixSpectralPathKernel η N x).map (fun p => p t) =
      (finiteMatrixEigenvalueSemigroup η N).kernel t x := by
  let H := positiveHermitianDiagonal x
  let S := matrixCanonicalMultiplicative η N
  have hx := measurable_finiteMatrixSpectralPath_apply η x
  rw [finiteMatrixSpectralPathKernel_apply, Measure.map_map (ContinuousMap.measurable_eval t) hx]
  have he : (fun p : Ωₘ[N] => finiteMatrixSpectralPath η x p t) =ᵐ[Pₘ[N]]
      fun w => positiveHermitianEigenvalues (matrixAffineEvaluate (H, S.affineParameters t w)) := by
    filter_upwards [ae_matrixContinuousAffineParameters (N := N) η] with w hw
    change positiveHermitianEigenvalues (matrixAffineEvaluate (H, matrixContinuousAffineParameters η w t)) = _
    rw [hw t]
  change (Pₘ[N]).map (fun w => finiteMatrixSpectralPath η x w t) = _
  rw [Measure.map_congr he]
  change _ = spectralMatrixKernel ((matrixMarkovSemigroup η N).kernel t) x
  rw [spectralMatrixKernel_apply]
  change _ = (S.affineKernel t H).map positiveHermitianEigenvalues
  have hm : Measurable (fun w : Ωₘ[N] => matrixAffineEvaluate (H,S.affineParameters t w)) :=
    continuous_matrixAffineEvaluate.measurable.comp (measurable_const.prodMk (S.measurable_affineParameters t))
  rw [S.affineKernel_apply, Measure.map_map continuous_positiveHermitianEigenvalues.measurable hm]
  rfl

/-- Markov law at each deterministic time, on events of the canonical
spectral past. The path modification agrees with the raw affine process
simultaneously at all times, so a past event has an actual Brownian-past
version. -/
theorem finiteMatrixSpectralPathKernel_onPastEvent (η : ℝ) (x : WFin N)
    (s t : Time) (A : Set (Path (WFin N))) (hA : MeasurableSet[pathFiltration s] A)
    (B : Set (WFin N)) (hB : MeasurableSet B) :
    finiteMatrixSpectralPathKernel η N x (A ∩ {p | p (s+t) ∈ B}) =
      ∫⁻ p in A, (finiteMatrixEigenvalueSemigroup η N).kernel t (p s) B
        ∂(finiteMatrixSpectralPathKernel η N x) := by
  let S := matrixCanonicalMultiplicative η N
  let H := positiveHermitianDiagonal x
  let Q := finiteMatrixEigenvalueSemigroup η N
  let Φ := finiteMatrixSpectralPath η x
  let Y (u : Time) (w : Ωₘ[N]) := matrixAffineEvaluate (H, S.affineParameters u w)
  let π := positiveHermitianEigenvalues (N := N)
  let D := π ⁻¹' B
  have hΦ : Measurable Φ := measurable_finiteMatrixSpectralPath_apply η x
  have hAb : MeasurableSet A := pathFiltration.le s A hA
  have hBf : MeasurableSet {p : Path (WFin N) | p (s+t) ∈ B} :=
    (ContinuousMap.measurable_eval (s+t)) hB
  have hD : MeasurableSet D := continuous_positiveHermitianEigenvalues.measurable hB
  have hq : Measurable (fun p : Path (WFin N) => Q.kernel t (p s) B) :=
    (Kernel.measurable_coe _ hB).comp (ContinuousMap.measurable_eval s)
  have hAe : ∀ᵐ w ∂Pₘ[N], ∀ u, Φ w u = π (Y u w) := by
    filter_upwards [ae_matrixContinuousAffineParameters (N := N) η] with w hw u
    change π (matrixAffineEvaluate (H,matrixContinuousAffineParameters η w u)) = _
    rw [hw u]
  have hAcomap : MeasurableSet[MeasurableSpace.comap
      (fun p : Path (WFin N) => fun j : Iic s => p j.val) inferInstance] A := by
    change MeasurableSet[Filtration.natural (fun u (p : Path (WFin N)) => p u) _ s] A at hA
    rwa [Filtration.natural_eq_comap] at hA
  obtain ⟨C,hC,hAeq⟩ := hAcomap
  let A' := (fun w : Ωₘ[N] => fun j : Iic s => π (Y j.val w)) ⁻¹' C
  have hA' : MeasurableSet[(matrixNaturalBrownianBasis N).filtration s] A' := by
    have hm (j : Iic s) : Measurable[(matrixNaturalBrownianBasis N).filtration s, inferInstance]
        (fun w : Ωₘ[N] => π (Y j.val w)) := by
      exact (continuous_positiveHermitianEigenvalues.measurable.comp
        (continuous_matrixAffineEvaluate.measurable.comp
          (measurable_const.prodMk (S.affineParameters_adapted j.val)))).mono
          ((matrixNaturalBrownianBasis N).filtration.mono j.property) le_rfl
    let m := (matrixNaturalBrownianBasis N).filtration s
    let F (w : Ωₘ[N]) (j : Iic s) := π (Y j.val w)
    have hF : Measurable[m, inferInstance] F :=
      @Measurable.of_eval _ _ _ m _ F hm
    exact hF hC
  have ha : Φ ⁻¹' A =ᵐ[Pₘ[N]] A' := by
    filter_upwards [hAe] with w hw
    have he : (fun j : Iic s => Φ w j.val) = (fun j : Iic s => π (Y j.val w)) :=
      funext fun j => hw j.val
    simp only [← hAeq, A', Set.mem_preimage, he]
  have hEvents : Φ ⁻¹' (A ∩ {p | p (s+t) ∈ B}) =ᵐ[Pₘ[N]] (A' ∩ Y (s+t) ⁻¹' D) := by
    filter_upwards [hAe,ha] with w hw he
    change (Φ w ∈ A ∧ Φ w (s+t) ∈ B) = (w ∈ A' ∧ π (Y (s+t) w) ∈ B)
    change (Φ w ∈ A) = (w ∈ A') at he
    rw [he, hw (s+t)]
  have hK (K : PositiveHermitian N) : S.affineKernel t K D = Q.kernel t (π K) B := by
    change (matrixMarkovSemigroup η N).kernel t K D = _
    show _ = spectralMatrixKernel ((matrixMarkovSemigroup η N).kernel t) (π K) B
    rw [spectralMatrixKernel_apply_of_equivariant _ (matrixMarkovSemigroup_unitary η t) K,
      Measure.map_apply continuous_positiveHermitianEigenvalues.measurable hB]
  rw [finiteMatrixSpectralPathKernel_apply, Measure.map_apply hΦ (hAb.inter hBf), measure_congr hEvents,
    matrixAffine_markov_onPastEvent S (fun a u => (((matrixNaturalBrownianBasis N).adapted a u).mono
      ((matrixNaturalBrownianBasis N).filtration.le u)).measurable)
      (faithfulFilteredBrownianBasis_independent_paths _) rfl H s t A' hA' D hD,
    Measure.restrict_map hΦ hAb, lintegral_map hq hΦ]
  simp only [hK]
  rw [Measure.restrict_congr_set ha]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := Pₘ[N]) hAe] with w hw
  change Q.kernel t (π (Y s w)) B = Q.kernel t (Φ w s) B
  rw [hw s]

/-- Continuous strong Markov paths for the canonical closed spectral kernels. -/
noncomputable def finiteMatrixSpectralPathFamily (η : ℝ) (N : ℕ) :
    PathFamily (finiteMatrixEigenvalueSemigroup η N) where
  kernel := finiteMatrixSpectralPathKernel η N
  markov := inferInstance
  starts := finiteMatrixSpectralPathKernel_starts η
  strongMarkov ν := by
    let P := finiteMatrixEigenvalueSemigroup η N
    have hDet (x : WFin N) : MarkovOnPathPast P (finiteMatrixSpectralPathKernel η N x) :=
      (markovOnPathPast_iff_events _ _).mpr (finiteMatrixSpectralPathKernel_onPastEvent η x)
    have hMix := MarkovOnPathPast.mix _ (ν : Measure (WFin N)) hDet
    apply hMix.strongMarkov
    intro t f
    letI := P.markov t
    exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp
      (continuous_finiteMatrixEigenvalueSemigroup_kernel η N t) f

end ISDE.Finite
