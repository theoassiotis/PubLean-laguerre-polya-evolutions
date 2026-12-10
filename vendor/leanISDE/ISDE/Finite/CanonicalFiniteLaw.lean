import ISDE.Finite.CanonicalFiniteLawConverse
import ISDE.Finite.CanonicalFiniteSDE
import ISDE.Finite.ScaledParticleSourceEquation
import ISDE.Finite.MatrixFinitePathMarkov




open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration

variable {N : ℕ}

/-- Divide every finite path coordinate by its rank. -/
noncomputable def scaleFiniteParticlePath (p : Path (WFin N)) : Path (WFin N) :=
  (⟨scaleFiniteRow,continuous_scaleFiniteRow⟩ : C(WFin N,WFin N)).comp p

theorem measurable_scaleFiniteParticlePath : Measurable (scaleFiniteParticlePath (N := N)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    continuous_scaleFiniteRow.measurable.comp (ContinuousMap.measurable_eval t)

/-- The closed matrix spectral path law in the exact coordinates of (10). -/
noncomputable def scaledFiniteMatrixSpectralPathLaw (η : ℝ) (y : WFin N) : ProbabilityMeasure (Path (WFin N)) :=
  (pointLaw (finiteMatrixSpectralPathFamily η N) y).map scaleFiniteParticlePath

private theorem isOpen_strictPositiveClosedRows (N : ℕ) :
    IsOpen {y : WFin N | StrictAnti y.val ∧ ∀ i, 0 < y.val i} := by
  have h₁ : IsOpen {y : WFin N | StrictAnti y.val} := by
    unfold StrictAnti
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply j).comp continuous_subtype_val) ((continuous_apply i).comp continuous_subtype_val)
  have h₂ : IsOpen {y : WFin N | ∀ i, 0 < y.val i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  exact h₁.inter h₂

set_option maxHeartbeats 1800000 in


theorem isFiniteLaw_scaledFiniteMatrixSpectralPathLaw (hN : 0 < N) (η : ℝ) (y : WFin N) :
    IsFiniteLaw η (scaleFiniteRow y) (scaledFiniteMatrixSpectralPathLaw η y) := by
  let P := faithfulBrownianMeasure N
  let A := faithfulFilteredBrownianBasis N
  let mB (i : Fin N) (t : Time) := ((A.adapted i t).mono (A.filtration.le t)).measurable
  let D := naturalFiniteSourceBrownianBasis A.B A.brownian mB (faithfulFilteredBrownianBasis_independent_paths N)
  have hD : iIndepFun (fun i w t => D.B i t w) P := faithfulFilteredBrownianBasis_independent_paths N
  obtain ⟨S,W,hW,hWS,hLaw⟩ := exists_closedParticleSolution_onBasis D hD η y
  let V := scaleFiniteParticlePath ∘ W
  have hV : Measurable V := measurable_scaleFiniteParticlePath.comp hW
  have hScaled : ∀ᵐ w ∂P, ∀ t i, (V w t).val i = S.X t w i / (N:ℝ) := by
    filter_upwards [hWS] with w hw t i
    change (W w t).val i / (N:ℝ) = _
    rw [hw t]
  have hν : ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure (FaithfulBrownianSpace N)) V =
      scaledFiniteMatrixSpectralPathLaw η y := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (scaleFiniteParticlePath ∘ W) = (finiteMatrixSpectralPathKernel η N y).map scaleFiniteParticlePath
    rw [← Measure.map_map measurable_scaleFiniteParticlePath hW, hLaw]
  rw [← hν]
  constructor
  · let U := {z : WFin N | StrictAnti z.val ∧ ∀ i, 0 < z.val i}
    have hGood : MeasurableSet {p : Path (WFin N) | p 0 = scaleFiniteRow y ∧ ∀ t > 0, p t ∈ U} :=
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet.inter
        (measurableSet_pathStaysIn_open_positive_times (isOpen_strictPositiveClosedRows N))
    have hA : ∀ᵐ p ∂P.map V, p 0 = scaleFiniteRow y ∧ ∀ t > 0, p t ∈ U := by
      apply (ae_map_iff hV.aemeasurable hGood).mpr
      have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
      filter_upwards [scaledParticlePath_ae_initial_strict S V hScaled hN,hScaled,S.strict] with w h₀ hv hs
      refine ⟨h₀.1,fun t ht => ⟨h₀.2.1 t ht,?_⟩⟩
      intro i
      rw [hv t i]
      exact div_pos ((hs t ht).2 i) hNR
    filter_upwards [hA] with p hp
    refine ⟨hp.1, fun t ht => (hp.2 t ht).1,fun h t => ?_⟩
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hp.1]
      exact h
    · exact hp.2 t ht
  · choose B hB hBD using fun i => exists_continuousPath_version (P := P)
      (0:ℝ) (D.B i) (mB i) (D.brownian i).cont
    have hVersion : ∀ᵐ w ∂P, ∀ i t, B i w t = D.B i t w := ae_all_iff.mpr hBD
    have hIncr (s t : Time) (hst : s ≤ t) :
        Indep (MeasurableSpace.comap (fun w i => D.B i t w - D.B i s w) inferInstance) (D.filtration s) P :=
      vector_increment_indep_past (fun i => (D.brownian i).toIsPreBrownianReal) mB hD hst
    let X (t : Time) (w : FaithfulBrownianSpace N) : Fin N → ℝ := (N:ℝ)⁻¹ • S.X t w
    have hXa : StronglyAdapted D.filtration X := fun t => (S.adapted t).const_smul ((N:ℝ)⁻¹)
    have hXV : ∀ᵐ w ∂P, ∀ t, (V w t).val = X t w := by
      filter_upwards [hScaled] with w hw t
      funext i
      simpa [X,div_eq_inv_mul] using hw t i
    exact solvesFiniteSDE_of_jointPathMap η V hV B hB
      (brownianDrivers_jointParticlePathMap D hD hIncr X hXa V hV hXV B hB hVersion)
      (scaledParticlePath_ae_drift_intervalIntegrable S V hScaled)
      (tendstoInMeasure_scaledParticle_itoSum_residual S V hScaled B hVersion)

/-- Multiply a row by its rank, the inverse of `scaleFiniteRow` at positive rank. -/
noncomputable def multiplyFiniteRowByRank (x : WFin N) : WFin N :=
  ⟨fun i => (N : ℝ) * x.val i,
    fun _ _ hij => mul_le_mul_of_nonneg_left (x.property.1 hij) (by positivity),
    fun i => mul_nonneg (by positivity) (x.property.2 i)⟩

@[simp] theorem scale_multiplyFiniteRowByRank (hN : 0 < N) (x : WFin N) :
    scaleFiniteRow (multiplyFiniteRowByRank x) = x := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Subtype.ext
  funext i
  change (N : ℝ) * x.val i / (N : ℝ) = x.val i
  rw [mul_comm, mul_div_cancel_right₀ _ hN']

/-- The finite system in the stated specification. Both existence
and uniqueness apply to every closed deterministic start. -/
noncomputable def canonicalFiniteSystem (η : ℝ) : FiniteSystem η where
  law n x := scaledFiniteMatrixSpectralPathLaw η (multiplyFiniteRowByRank x)
  spec n x := by
    simpa only [scale_multiplyFiniteRowByRank (Nat.succ_pos n)] using
      isFiniteLaw_scaledFiniteMatrixSpectralPathLaw (Nat.succ_pos n) η (multiplyFiniteRowByRank x)
  unique n x ν hν := ProbabilityMeasure.toMeasure_injective
    (IsFiniteLaw.toMeasure_eq_scaled_finiteMatrixSpectralPathKernel (Nat.succ_pos n) η x _
      (scale_multiplyFiniteRowByRank (Nat.succ_pos n) x) ν hν)

theorem finiteSystemExists : FiniteSystemExists := fun η => ⟨canonicalFiniteSystem η⟩

end ISDE.Finite
