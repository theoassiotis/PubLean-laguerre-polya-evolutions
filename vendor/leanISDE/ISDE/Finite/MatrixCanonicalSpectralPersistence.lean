import ISDE.Finite.MatrixFinitePaths
import ISDE.Finite.MatrixSpectralNoncollision
import Mathlib.MeasureTheory.Measure.Prod

/-! Simplicity persists after a deterministic simple time of the canonical
matrix path. The affine restart acts independently of the past matrix. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.BrownianFutureIndependence
open MatrixBougerol.WholePathMeasurability

variable {N : ℕ}

local notation "Ωₘ" => FaithfulBrownianSpace (Fintype.card (MatrixDriver N))
local notation "Pₘ" => faithfulBrownianMeasure (Fintype.card (MatrixDriver N))

private noncomputable def spectralVandermonde (H : PositiveHermitian N) : ℝ :=
  descendingVandermonde (positiveHermitianEigenvalues H).val

private theorem continuous_spectralVandermonde : Continuous (spectralVandermonde (N := N)) :=
  contDiff_descendingVandermonde.continuous.comp
    (continuous_subtype_val.comp continuous_positiveHermitianEigenvalues)

private theorem spectralVandermonde_pos_iff (H : PositiveHermitian N) :
    0 < spectralVandermonde H ↔ StrictAnti (positiveHermitianEigenvalues H).val := by
  have he : matrixCoordinateSpectrum (matrixCoordinates N H.val) = (positiveHermitianEigenvalues H).val := by
    change orderedHermitianEigenvalues ((matrixCoordinates N).symm (matrixCoordinates N H.val)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  unfold spectralVandermonde
  rw [← he]
  exact matrixCoordinateVandermonde_pos_iff (matrixCoordinates N H.val)

private noncomputable def compactTimeSample (n : ℕ) : ℕ → Icc (0:Time) (n:Time) := by
  let : Nonempty (Icc (0:Time) (n:Time)) := ⟨⟨0,⟨le_rfl,zero_le⟩⟩⟩
  exact TopologicalSpace.denseSeq _

private theorem denseRange_compactTimeSample (n : ℕ) : DenseRange (compactTimeSample n) := by
  let : Nonempty (Icc (0:Time) (n:Time)) := ⟨⟨0,⟨le_rfl,zero_le⟩⟩⟩
  exact TopologicalSpace.denseRange_denseSeq (Icc (0:Time) (n:Time))

private noncomputable def futureVandermonde
    (p : PositiveHermitian N × (Time → PositiveMatrixAffineParameters N)) (t : Time) : ℝ :=
  spectralVandermonde (matrixAffineEvaluate (p.1,p.2 t))

private def futureSimple (p : PositiveHermitian N × (Time → PositiveMatrixAffineParameters N)) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ,
    (1:ℝ) / ((m:ℝ)+1) ≤ futureVandermonde p (compactTimeSample n k).val

private theorem measurableSet_futureSimple : MeasurableSet
    {p : PositiveHermitian N × (Time → PositiveMatrixAffineParameters N) | futureSimple p} := by
  have he : {p : PositiveHermitian N × (Time → PositiveMatrixAffineParameters N) | futureSimple p} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {p | (1:ℝ)/((m:ℝ)+1) ≤ futureVandermonde p (compactTimeSample n k).val} := by
    ext p
    simp only [Set.mem_ofPred_eq,mem_iInter,mem_iUnion,futureSimple]
  rw [he]
  apply MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k => ?_
  exact measurableSet_le measurable_const (continuous_spectralVandermonde.measurable.comp
    (continuous_matrixAffineEvaluate.measurable.comp (measurable_fst.prodMk
      ((measurable_pi_apply (compactTimeSample n k).val).comp measurable_snd))))

private theorem futureSimple_iff_of_continuous
    (H : PositiveHermitian N) (p : Time → PositiveMatrixAffineParameters N) (hp : Continuous p) :
    futureSimple (H,p) ↔ ∀ t, StrictAnti (positiveHermitianEigenvalues (matrixAffineEvaluate (H,p t))).val := by
  let f (t : Time) := futureVandermonde (H,p) t
  have hf : Continuous f := continuous_spectralVandermonde.comp
    (continuous_matrixAffineEvaluate.comp (continuous_const.prodMk hp))
  constructor
  · intro h t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨m,hm⟩ := h n
    let U := {u : Icc (0:Time) (n:Time) | (1:ℝ)/((m:ℝ)+1) ≤ f u.val}
    have hU : IsClosed U := isClosed_le continuous_const (hf.comp continuous_subtype_val)
    have hRange : range (compactTimeSample n) ⊆ U := by
      rintro _ ⟨k,rfl⟩
      exact hm k
    have hMem : (⟨t,zero_le,hn.le⟩ : Icc (0:Time) (n:Time)) ∈ U :=
      closure_minimal hRange hU ((denseRange_compactTimeSample n) _)
    exact (spectralVandermonde_pos_iff _).mp ((by positivity : 0 < (1:ℝ)/((m:ℝ)+1)).trans_le hMem)
  · intro h n
    obtain ⟨t,ht,hMin⟩ := (isCompact_Icc : IsCompact (Icc (0:Time) (n:Time))).exists_isMinOn
      ⟨0,zero_le,zero_le⟩ hf.continuousOn
    have hPos : 0 < f t := (spectralVandermonde_pos_iff _).mpr (h t)
    obtain ⟨m,hm⟩ := exists_nat_gt ((f t)⁻¹)
    have h₁ : (f t)⁻¹ ≤ (m:ℝ)+1 := hm.le.trans (le_add_of_nonneg_right zero_le_one)
    have h₂ : 1/((m:ℝ)+1) ≤ f t := by
      simpa only [one_div,inv_inv] using
        (inv_le_inv₀ (by positivity : 0 < (m:ℝ)+1) (inv_pos.mpr hPos)).mpr h₁
    exact ⟨m,fun k => h₂.trans (hMin (compactTimeSample n k).property)⟩

private theorem ae_matrixAffineEvaluate_eq_solution (η : ℝ) (H : PositiveHermitian N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η H.val) :
    ∀ᵐ w ∂Pₘ, ∀ t : Time, (matrixAffineEvaluate (H,(matrixCanonicalMultiplicative η N).affineParameters t w)).val =
      X.matrix t w := by
  let S := matrixCanonicalMultiplicative η N
  filter_upwards [S.affineParameters_exact,S.inverse_eq_inv,matrixSDESolution_eq_affineRepresentation X S]
    with w he hi hX t
  change (matrixAffineEvaluate (H,S.affineParameters t w)).val = X.matrix t w
  apply Subtype.ext
  simp only [matrixAffineEvaluate, positiveHermitianAffine_coe, (he t).1, (he t).2,
    hX t, matrixAffineRepresentation, (hi t).2]

private theorem ae_futureSimple_of_strict_start (η : ℝ) (H : PositiveHermitian N)
    (hH : StrictAnti (positiveHermitianEigenvalues H).val) :
    ∀ᵐ w ∂Pₘ, futureSimple (H,fun t => (matrixCanonicalMultiplicative η N).affineParameters t w) := by
  obtain ⟨X⟩ := exists_matrixSDESolution (matrixNaturalBrownianBasis N) η H.val
  filter_upwards [ae_matrixAffineEvaluate_eq_solution η H X, X.ae_strict_orderedHermitianEigenvalues hH,
    (matrixCanonicalMultiplicative η N).affineParameters_continuous] with w he hs hc
  apply (futureSimple_iff_of_continuous H _ hc).mpr
  intro t
  change StrictAnti (orderedHermitianEigenvalues (matrixAffineEvaluate
    (H,(matrixCanonicalMultiplicative η N).affineParameters t w)).val)
  rw [he t]
  exact hs t

set_option maxHeartbeats 1900000 in
private theorem ae_canonicalAffineSpectrum_persists_from_simple (η : ℝ) (H : PositiveHermitian N) (s : Time) :
    let S := matrixCanonicalMultiplicative η N
    ∀ᵐ w ∂Pₘ, StrictAnti (positiveHermitianEigenvalues (matrixAffineEvaluate (H,S.affineParameters s w))).val →
      ∀ t : Time, StrictAnti (positiveHermitianEigenvalues (matrixAffineEvaluate (H,S.affineParameters (s+t) w))).val := by
  dsimp only
  let D := matrixNaturalBrownianBasis N
  let S := matrixCanonicalMultiplicative η N
  let mB := fun a t => ((D.adapted a t).mono (D.filtration.le t)).measurable
  have hD : iIndepFun (fun a w t => D.B a t w) Pₘ := faithfulFilteredBrownianBasis_independent_paths _
  obtain ⟨V,hShift,hLaw⟩ := S.exists_natural_restart hD s
  let E := shiftedSourceBrownianBasis D s
  let mE := fun a t => ((E.adapted a t).mono (E.filtration.le t)).measurable
  let M (w : Ωₘ) := matrixAffineEvaluate (H,S.affineParameters s w)
  let Q (w : Ωₘ) (t : Time) := V.affineParameters t w
  let A (w : Ωₘ) (t : Time) := S.affineParameters t w
  have hind : Indep (MeasurableSpace.comap (fun w (p : MatrixDriverIndex N × Time) => E.B p.1 p.2 w)
      inferInstance) (D.filtration s) Pₘ := future_indep_natural
    (fun a => (D.brownian a).toIsPreBrownianReal) mB hD s
  have hM : Measurable[D.filtration s, inferInstance] M :=
    continuous_matrixAffineEvaluate.measurable.comp (measurable_const.prodMk (S.affineParameters_adapted s))
  have hQ : Measurable[MeasurableSpace.comap (fun w (p : MatrixDriverIndex N × Time) => E.B p.1 p.2 w)
      inferInstance, inferInstance] Q := by
    let m := MeasurableSpace.comap (fun w (p : MatrixDriverIndex N × Time) => E.B p.1 p.2 w) inferInstance
    have h (t : Time) : Measurable[m,inferInstance] (fun w => Q w t) :=
      (V.affineParameters_adapted t).mono (naturalFiltration_le_wholePath mE t) le_rfl
    exact @Measurable.of_eval _ _ _ m _ Q h
  have hQm : Measurable Q := measurable_pi_iff.mpr fun t => V.measurable_affineParameters t
  have hMm : Measurable M := hM.mono (D.filtration.le s) le_rfl
  have hi : IndepFun M Q Pₘ := indep_of_indep_of_le_left
    (indep_of_indep_of_le_right hind.symm hQ.comap_le) hM.comap_le
  have hQA : IdentDistrib Q A Pₘ Pₘ := hLaw.comp (Measurable.of_eval fun t => measurable_matrixParametersAt t)
  let F (p : PositiveHermitian N × (Time → PositiveMatrixAffineParameters N)) :=
    StrictAnti (positiveHermitianEigenvalues p.1).val → futureSimple p
  have hMeas : MeasurableSet {p | F p} := by
    let J := {p : PositiveHermitian N × (Time → PositiveMatrixAffineParameters N) | 0 < spectralVandermonde p.1}
    have hJ : MeasurableSet J := measurableSet_lt measurable_const
      (continuous_spectralVandermonde.measurable.comp measurable_fst)
    have hEq : {p | F p} = Jᶜ ∪ {p | futureSimple p} := by
      ext p
      simp [F,J,spectralVandermonde_pos_iff, imp_iff_not_or]
    rw [hEq]
    exact hJ.compl.union measurableSet_futureSimple
  have : IsProbabilityMeasure ((Pₘ).map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQm.aemeasurable).mpr inferInstance
  have hProd : ∀ᵐ p ∂((Pₘ).map M).prod ((Pₘ).map Q), F p := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
    apply Eventually.of_forall
    intro K
    apply (ae_map_iff hQm.aemeasurable (measurable_const.prodMk measurable_id hMeas)).mpr
    by_cases hK : StrictAnti (positiveHermitianEigenvalues K).val
    · have hKMeas : MeasurableSet {p | futureSimple (K,p)} :=
        (measurable_const.prodMk measurable_id) measurableSet_futureSimple
      exact (hQA.symm.ae_snd hKMeas (ae_futureSimple_of_strict_start η K hK)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hK h).elim
  have hF : ∀ᵐ w ∂Pₘ, F (M w,Q w) := by
    apply (ae_map_iff (hMm.prodMk hQm).aemeasurable hMeas).mp
    rw [hi.map_prod_eq_prod_map_map hMm.aemeasurable hQm.aemeasurable]
    exact hProd
  let d := TopologicalSpace.denseSeq Time
  have hRestart : ∀ᵐ w ∂Pₘ, ∀ n : ℕ,
      matrixAffineEvaluate (H,A w (s+d n)) = matrixAffineEvaluate (M w,Q w (d n)) :=
    ae_all_iff.mpr fun n => (S.affineParameters_restart_comp V s (d n) hShift).mono fun _ h => h H
  filter_upwards [hF,hRestart,S.affineParameters_continuous,V.affineParameters_continuous] with w hF hRestart hA hQ
  intro hM t
  have hLeft : Continuous (fun u : Time => matrixAffineEvaluate (H,A w (s+u))) :=
    continuous_matrixAffineEvaluate.comp (continuous_const.prodMk (hA.comp (continuous_const.add continuous_id)))
  have hRight : Continuous (fun u : Time => matrixAffineEvaluate (M w,Q w u)) :=
    continuous_matrixAffineEvaluate.comp (continuous_const.prodMk hQ)
  have he := (TopologicalSpace.denseRange_denseSeq (α := Time)).equalizer hLeft hRight (funext hRestart)
  change StrictAnti (positiveHermitianEigenvalues (matrixAffineEvaluate (H,A w (s+t)))).val
  rw [congrFun he t]
  exact (futureSimple_iff_of_continuous (M w) (Q w) hQ).mp (hF hM) t

/-- The canonical spectral path almost surely remains strictly ordered
after any fixed time at which it has strictly ordered coordinates. -/
theorem ae_finiteMatrixSpectralPath_persists_from_simple (η : ℝ) (x : WFin N) (s : Time) :
    ∀ᵐ w ∂Pₘ, StrictAnti (finiteMatrixSpectralPath η x w s).val →
      ∀ t : Time, s ≤ t → StrictAnti (finiteMatrixSpectralPath η x w t).val := by
  let H := positiveHermitianDiagonal x
  filter_upwards [ae_matrixContinuousAffineParameters (N := N) η,
    ae_canonicalAffineSpectrum_persists_from_simple η H s] with w he hp
  have hEq (u : Time) : finiteMatrixSpectralPath η x w u =
      positiveHermitianEigenvalues (matrixAffineEvaluate (H,(matrixCanonicalMultiplicative η N).affineParameters u w)) := by
    change positiveHermitianEigenvalues (matrixAffineEvaluate (H,matrixContinuousAffineParameters η w u)) = _
    rw [he u]
  intro hs t ht
  rw [hEq s] at hs
  rw [hEq t, ← add_tsub_cancel_of_le ht]
  exact hp hs (t-s)

/-- A deterministic sequence of almost surely simple times tending to
zero implies simplicity simultaneously at all strictly positive times. -/
theorem ae_finiteMatrixSpectralPath_strict_positive_of_simple_times (η : ℝ) (x : WFin N)
    (s : ℕ → Time) (h₀ : Tendsto s atTop (𝓝 0))
    (hs : ∀ n, ∀ᵐ w ∂Pₘ, StrictAnti (finiteMatrixSpectralPath η x w (s n)).val) :
    ∀ᵐ w ∂Pₘ, ∀ t : Time, 0 < t → StrictAnti (finiteMatrixSpectralPath η x w t).val := by
  filter_upwards [ae_all_iff.mpr hs,
    ae_all_iff.mpr (fun n => ae_finiteMatrixSpectralPath_persists_from_simple η x (s n))] with w hw hp t ht
  obtain ⟨n,hn⟩ := (h₀.eventually (Iio_mem_nhds ht)).exists
  exact hp n (hw n) t hn.le

end ISDE.Finite
