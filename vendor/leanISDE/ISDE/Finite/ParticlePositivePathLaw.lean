import ISDE.Finite.ParticleClosedStartLimitLaw
import ISDE.Finite.MatrixAffinePositive

/-! The positive-time compact-open path event and its transfer from the
exact matrix law to a closed-start common-noise limit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- Staying in an open subset at every strictly positive time is measurable
in the compact-open continuous path space. -/
theorem measurableSet_pathStaysIn_open_positive_times {E : Type*}
    [TopologicalSpace E] [MeasurableSpace (Path E)] [OpensMeasurableSpace (Path E)]
    {U : Set E} (hU : IsOpen U) : MeasurableSet {p : Path E | ∀ t > 0, p t ∈ U} := by
  let K (n : ℕ) : Set Time := Icc (((n : ℝ≥0) + 1)⁻¹) ((n : ℝ≥0) + 1)
  have hK (t : Time) (ht : 0 < t) : ∃ n, t ∈ K n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max t t⁻¹)
    have hnt : t ≤ (n : ℝ≥0) + 1 := (le_max_left t t⁻¹).trans (hn.le.trans (le_add_of_nonneg_right zero_le))
    have hni : t⁻¹ ≤ (n : ℝ≥0) + 1 := (le_max_right t t⁻¹).trans (hn.le.trans (le_add_of_nonneg_right zero_le))
    have hi := (inv_le_inv₀ (show (0:ℝ≥0) < (n:ℝ≥0)+1 by positivity) (inv_pos.mpr ht)).mpr hni
    exact ⟨n,by simpa only [K,mem_Icc,inv_inv] using And.intro hi hnt⟩
  have hEq : {p : Path E | ∀ t > 0, p t ∈ U} = ⋂ n, {p : Path E | MapsTo p (K n) U} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h n t ht => h t ((inv_pos.mpr (show (0:ℝ≥0) < (n:ℝ≥0)+1 by positivity)).trans_le ht.1),?_⟩
    intro h t ht
    obtain ⟨n,hn⟩ := hK t ht
    exact h n hn
  rw [hEq]
  exact MeasurableSet.iInter fun _ => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet

variable {N : ℕ}

private def positiveClosedRows (N : ℕ) : Set (WFin N) := {x | ∀ i, 0 < x.val i}

private theorem isOpen_positiveClosedRows (N : ℕ) : IsOpen (positiveClosedRows N) := by
  unfold positiveClosedRows
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

/-- All the coordinates of the canonical closed finite spectral path are
positive at every positive time on one event of full measure. -/
theorem ae_finiteMatrixSpectralPath_positive (η : ℝ) (x : WFin N) :
    ∀ᵐ w ∂faithfulBrownianMeasure (Fintype.card (MatrixDriver N)),
      ∀ t : Time, 0 < t → ∀ i, 0 < (finiteMatrixSpectralPath η x w t).val i := by
  let H := positiveHermitianDiagonal x
  obtain ⟨M⟩ := exists_matrixSDESolution (matrixNaturalBrownianBasis N) η H.val
  filter_upwards [ae_finiteMatrixSpectralPath_eq_solution η x M, M.ae_posDef H.property]
    with w hEq hPos t ht i
  rw [hEq t]
  exact (posDef_iff_orderedHermitianEigenvalues_pos _).mp (hPos t ht) i

/-- Positive-time residence in an open set passes under equality with
the full canonical spectral path law. -/
theorem ae_pathStaysIn_of_pathLaw_eq_finiteMatrixSpectralPathKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (η : ℝ) (x : WFin N)
    (V : Ω → Path (WFin N)) (hV : Measurable V)
    (hLaw : P.map V = finiteMatrixSpectralPathKernel η N x) {U : Set (WFin N)} (hU : IsOpen U)
    (hSource : ∀ᵐ w ∂faithfulBrownianMeasure (Fintype.card (MatrixDriver N)),
      ∀ t : Time, 0 < t → finiteMatrixSpectralPath η x w t ∈ U) :
    ∀ᵐ w ∂P, ∀ t : Time, 0 < t → V w t ∈ U := by
  have hId : IdentDistrib (finiteMatrixSpectralPath η x) V
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))) P :=
    ⟨(measurable_finiteMatrixSpectralPath_apply η x).aemeasurable,hV.aemeasurable,
      (finiteMatrixSpectralPathKernel_apply η x).symm.trans hLaw.symm⟩
  exact hId.ae_snd (measurableSet_pathStaysIn_open_positive_times hU) hSource

/-- Positive-time strict positivity passes under equality with the full
canonical spectral path law. -/
theorem ae_positive_of_pathLaw_eq_finiteMatrixSpectralPathKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (η : ℝ) (x : WFin N)
    (V : Ω → Path (WFin N)) (hV : Measurable V)
    (hLaw : P.map V = finiteMatrixSpectralPathKernel η N x) :
    ∀ᵐ w ∂P, ∀ t : Time, 0 < t → ∀ i, 0 < (V w t).val i :=
  ae_pathStaysIn_of_pathLaw_eq_finiteMatrixSpectralPathKernel η x V hV hLaw
    (isOpen_positiveClosedRows N) (ae_finiteMatrixSpectralPath_positive η x)

end ISDE.Finite
