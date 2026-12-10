import ISDE.Characteristic.FiniteEmbeddedPaths
import ISDE.Characteristic.FiniteResidualMartingales
import ISDE.Characteristic.StoppingPastTests

/-! The finite residual and compensated products on the enhanced scaled
path law in §4.2 of arXiv:2408.00717v2. The enhanced path filtration gives
exactly the allowed past tests after pullback to the finite path. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open ISDE.Finite LaguerreGeneral.Internal

/-- The finite stochastic residual transported by the scaled embedding (41).
Indices outside the finite rank are assigned zero. -/
noncomputable def finiteEmbeddedResidual (η : ℝ) (n i : ℕ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  if h : i < n + 1 then finiteParticleResidual η ⟨i,h⟩ t (takeFinitePath (n + 1) p) else 0

/-- The diagonal covariance primitive of the enhanced particle residuals. -/
noncomputable def enhancedParticleBracket (i j : ℕ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), if i = j then
    (particles (p r.toNNReal)).val i * (particles (p r.toNNReal)).val j else 0

@[simp] theorem finiteEmbeddedResidual_embedPath (η : ℝ) (n : ℕ) (i : Fin (n + 1))
    (t : Time) (p : Path (WFin (n + 1))) :
    finiteEmbeddedResidual η n i.val t (embedPath p) = finiteParticleResidual η i t p := by
  rw [finiteEmbeddedResidual,dite_eq_left i.isLt,takeFinitePath_embedPath]

private theorem particle_embedPath_at_finite {N : ℕ} (p : Path (WFin N)) (t : Time) (i : Fin N) :
    (particles (embedPath p t)).val i.val = (p t).val i := dite_eq_left i.isLt

@[simp] theorem enhancedParticleBracket_embedPath {N : ℕ} (i j : Fin N) (t : Time)
    (p : Path (WFin N)) :
    enhancedParticleBracket i.val j.val t (embedPath p) = finiteParticleBracket i j t p := by
  unfold enhancedParticleBracket finiteParticleBracket
  by_cases he : i = j
  · subst j
    simp only [ite_true,particle_embedPath_at_finite]
  · have he' : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [he,he',ite_false]

/-- Measurability in the path and its possibly random evaluation time. -/
theorem measurable_uncurry_finiteEmbeddedResidual (η : ℝ) (n i : ℕ) :
    Measurable (uncurry (finiteEmbeddedResidual η n i)) := by
  by_cases h : i < n + 1
  · change Measurable (fun z : Time × Path OmegaPlus => finiteEmbeddedResidual η n i z.1 z.2)
    simp only [finiteEmbeddedResidual,dite_eq_left h]
    exact (measurable_uncurry_finiteParticleResidual η ⟨i,h⟩).comp
      (measurable_fst.prodMk ((continuous_takeFinitePath _).measurable.comp measurable_snd))
  · change Measurable (fun z : Time × Path OmegaPlus => finiteEmbeddedResidual η n i z.1 z.2)
    simp only [finiteEmbeddedResidual,dite_eq_right h]
    exact measurable_const

theorem measurable_finiteEmbeddedResidual (η : ℝ) (n i : ℕ) (t : Time) :
    Measurable (finiteEmbeddedResidual η n i t) :=
  (measurable_uncurry_finiteEmbeddedResidual η n i).comp (measurable_const.prodMk measurable_id)

/-- The enhanced bracket remains measurable at a random time. -/
theorem measurable_uncurry_enhancedParticleBracket (i j : ℕ) :
    Measurable (uncurry (enhancedParticleBracket i j)) := by
  let A : Set ((Time × Path OmegaPlus) × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (z.1.1 : ℝ)}
  have ht : Measurable (fun z : (Time × Path OmegaPlus) × ℝ => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ht)
  let g (p : Path OmegaPlus) (r : ℝ) := if i = j then
    (particles (p r.toNNReal)).val i * (particles (p r.toNNReal)).val j else 0
  have hEval : Continuous (fun z : Path OmegaPlus × ℝ => z.1 z.2.toNNReal) := by
    exact continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hCoord (k : ℕ) : Measurable (fun z : Path OmegaPlus × ℝ => (particles (z.1 z.2.toNNReal)).val k) :=
    (((continuous_apply k).comp (continuous_subtype_val.comp continuous_particles)).comp hEval).measurable
  have hg : Measurable (uncurry g) := by
    change Measurable (fun z : Path OmegaPlus × ℝ => g z.1 z.2)
    by_cases he : i = j
    · simp only [g,ite_eq_left he]
      exact (hCoord i).mul (hCoord j)
    · simp only [g,ite_eq_right he]
      exact measurable_const
  let H := A.indicator (fun z : (Time × Path OmegaPlus) × ℝ => g z.1.2 z.2)
  have hm : Measurable H :=
    (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator hA
  have hI : Measurable (fun z => ∫ r, H (z,r)) := hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (z : Time × Path OmegaPlus) :
      enhancedParticleBracket i j z.1 z.2 = ∫ r, H (z,r) := by
    unfold enhancedParticleBracket
    rw [intervalIntegral.integral_of_le z.1.coe_nonneg,← integral_indicator measurableSet_Ioc]
    rfl
  change Measurable (fun z : Time × Path OmegaPlus => enhancedParticleBracket i j z.1 z.2)
  simpa only [← he] using hI

private theorem measurable_embedPath_pathFiltration {N : ℕ} (t : Time) :
    Measurable[pathFiltration t,pathFiltration t] (embedPath : Path (WFin N) → Path OmegaPlus) := by
  rw [measurable_iff_comap_le, pathFiltration, Filtration.natural_eq_comap, MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (fun (p : Path (WFin N)) (r : Iic t) => embedScaled (p r)) inferInstance ≤
    pathFiltration t
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro r
  have hEval : StronglyAdapted (pathFiltration (E := WFin N)) (fun s (p : Path (WFin N)) => p s) :=
    Filtration.stronglyAdapted_natural (fun s => (ContinuousMap.measurable_eval s).stronglyMeasurable)
  exact (continuous_embedScaled.measurable.comp
    ((hEval r).mono (pathFiltration.mono r.property)).measurable).comap_le

private theorem takeFinitePath_stopPathAtTime (N : ℕ) (p : Path OmegaPlus) (t : Time) :
    takeFinitePath N (stopPathAtTime p t) = stopPathAtTime (takeFinitePath N p) t := by
  ext s i
  rfl

private theorem finiteParticleResidual_stopPathAtTime {N : ℕ} (η : ℝ) (i : Fin N)
    (t : Time) (p : Path (WFin N)) :
    finiteParticleResidual η i t (stopPathAtTime p t) = finiteParticleResidual η i t p := by
  unfold finiteParticleResidual finiteDriftRate
  simp only [stopPathAtTime_apply,min_self,zero_min]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

theorem finiteEmbeddedResidual_stopPathAtTime (η : ℝ) (n i : ℕ) (t : Time) (p : Path OmegaPlus) :
    finiteEmbeddedResidual η n i t (stopPathAtTime p t) = finiteEmbeddedResidual η n i t p := by
  by_cases h : i < n + 1
  · simp only [finiteEmbeddedResidual,dite_eq_left h,takeFinitePath_stopPathAtTime,finiteParticleResidual_stopPathAtTime]
  · simp only [finiteEmbeddedResidual,dite_eq_right h]

/-- The literal finite residual on an enhanced path reads only its past. -/
theorem stronglyAdapted_finiteEmbeddedResidual (η : ℝ) (n i : ℕ) :
    StronglyAdapted pathFiltration (finiteEmbeddedResidual η n i) := by
  intro t
  have h := ((measurable_finiteEmbeddedResidual η n i t).comp
    (measurable_stopPathAtTime_pathFiltration (E := OmegaPlus) t)).stronglyMeasurable
  have he : finiteEmbeddedResidual η n i t ∘ (fun p => stopPathAtTime p t) =
      finiteEmbeddedResidual η n i t := funext (finiteEmbeddedResidual_stopPathAtTime η n i t)
  rwa [he] at h

@[simp] theorem finiteEmbeddedResidual_zero (η : ℝ) (n i : ℕ) (p : Path OmegaPlus) :
    finiteEmbeddedResidual η n i 0 p = 0 := by
  by_cases h : i < n + 1 <;> simp [finiteEmbeddedResidual,h,finiteParticleResidual]

/-- The literal finite drift is continuous in time along a strictly
ordered row path. -/
theorem Finite.continuous_finiteDriftRate_of_strict {N : ℕ} (η : ℝ) (i : Fin N)
    (p : Path (WFin N)) (hp : ∀ t, StrictAnti (p t).val) :
    Continuous (finiteDriftRate η i p) := by
  have hRow : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
  have hCoord (a : Fin N) : Continuous (fun r : ℝ => (p r.toNNReal).val a) :=
    ((continuous_apply a).comp hRow).comp continuous_real_toNNReal
  have hInt (j : Fin N) : Continuous (fun r : ℝ => interaction (p r.toNNReal).val i j) := by
    by_cases h : j = i
    · simp only [interaction,ite_eq_left h]
      exact continuous_const
    · simp only [interaction,ite_eq_right h]
      exact ((hCoord i).mul (hCoord j)).div ((hCoord i).sub (hCoord j))
        (fun r he => h ((hp r.toNNReal).injective (sub_eq_zero.mp he)).symm)
  unfold finiteDriftRate finiteDrift
  exact (((hCoord i).const_mul (-(η/2))).add continuous_const).add
    (continuous_finsetSum _ fun j _ => hInt j)

/-- Strict order of the finite rows makes the residual a continuous time
signal on the original enhanced sample path. -/
theorem continuous_finiteEmbeddedResidual_of_strict (η : ℝ) (n i : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, StrictAnti (takeFinitePath (n + 1) p t).val) :
    Continuous (fun t => finiteEmbeddedResidual η n i t p) := by
  by_cases hi : i < n + 1
  · let Z := takeFinitePath (n + 1) p
    let k : Fin (n + 1) := ⟨i,hi⟩
    have hZ : Continuous (fun t => (Z t).val) := continuous_subtype_val.comp Z.continuous
    have hD := Finite.continuous_finiteDriftRate_of_strict η k Z hp
    have hP : Continuous (fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ), finiteDriftRate η k Z r) :=
      (intervalIntegral.continuous_primitive (fun a b => hD.intervalIntegrable (μ := volume) a b) 0).comp
        (continuous_subtype_val : Continuous (fun t : Time => (t : ℝ)))
    have hR : Continuous (fun t => finiteParticleResidual η k t Z) :=
      (((continuous_apply k).comp hZ).sub continuous_const).sub hP
    simpa only [finiteEmbeddedResidual,dite_eq_left hi] using hR
  · simp only [finiteEmbeddedResidual,dite_eq_right hi]
    exact continuous_const

private theorem embedded_stopped_past_identities_of_pullback {N : ℕ}
    (P : Measure (Path (WFin N)))
    (M : Time → Path OmegaPlus → ℝ) (hM : ∀ t, AEStronglyMeasurable (M t) (P.map embedPath))
    (R : Time → Path (WFin N) → ℝ) (hPull : ∀ t p, M t (embedPath p) = R t p)
    (hInt : ∀ t, Integrable (R t) P)
    (hEq : ∀ s t, s ≤ t → ∀ A : Set (Path (WFin N)), MeasurableSet[pathFiltration s] A →
      (∫ p in A, R t p ∂P) = ∫ p in A, R s p ∂P) :
    (∀ t, Integrable (M t) (P.map embedPath)) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
        (∫ p in A, M t p ∂P.map embedPath) = ∫ p in A, M s p ∂P.map embedPath := by
  refine ⟨fun t => ?_,?_⟩
  · apply (integrable_map_measure (hM t) measurable_embedPath.aemeasurable).mpr
    rw [show M t ∘ embedPath = R t from funext (hPull t)]
    exact hInt t
  intro s t hst A hA
  have hAm : MeasurableSet A := (pathFiltration.le s) _ hA
  rw [setIntegral_map hAm (hM t) measurable_embedPath.aemeasurable,
    setIntegral_map hAm (hM s) measurable_embedPath.aemeasurable]
  simpa only [hPull] using hEq s t hst _ ((measurable_embedPath_pathFiltration s) hA)

set_option maxHeartbeats 1000000 in
/-- Both finite stopped martingale identities on the enhanced path law.
The first and second tested coordinates must belong to the finite rank.
Only the original coordinates on the stopped prefix need the bound. -/
theorem scaledPathLaw_stoppedEmbeddedResiduals_setIntegral_eq {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n + 1)) (q : Time → Path OmegaPlus → ℝ)
    (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂(scaledPathLaw F n x).toMeasure, Continuous (fun t => q t p)) (T C : Time)
    (hBound : ∀ᵐ p ∂(scaledPathLaw F n x).toMeasure, ∀ r ≤ boundedClosedExitTime q T p,
      ∀ k < n + 1, ‖(particles (p r)).val k‖ ≤ (C : ℝ))
    (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) :
    let μ := (scaledPathLaw F n x).toMeasure
    let τ := boundedClosedExitTime q T
    let U (t : Time) (p : Path OmegaPlus) := finiteEmbeddedResidual η n i (min t (τ p)) p
    let V (t : Time) (p : Path OmegaPlus) := U t p * finiteEmbeddedResidual η n j (min t (τ p)) p -
      enhancedParticleBracket i j (min t (τ p)) p
    ((∀ t, Integrable (U t) μ) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
        (∫ p in A, U t p ∂μ) = ∫ p in A, U s p ∂μ) ∧
    ((∀ t, Integrable (V t) μ) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
        (∫ p in A, V t p ∂μ) = ∫ p in A, V s p ∂μ) := by
  let P := (F.law n x).toMeasure
  let μ := (scaledPathLaw F n x).toMeasure
  let τ := boundedClosedExitTime q T
  let U (t : Time) (p : Path OmegaPlus) := finiteEmbeddedResidual η n i (min t (τ p)) p
  let V (t : Time) (p : Path OmegaPlus) := U t p * finiteEmbeddedResidual η n j (min t (τ p)) p -
    enhancedParticleBracket i j (min t (τ p)) p
  have hMap : P.map embedPath = μ := by
    change P.map embedPath = ((F.law n x).map embedPath).toMeasure
    rw [ProbabilityMeasure.toMeasure_map]
  let qF (t : Time) (p : Path (WFin (n + 1))) := q t (embedPath p)
  have hFa : StronglyAdapted pathFiltration qF := fun t =>
    ((hqa t).measurable.comp (measurable_embedPath_pathFiltration (N := n+1) t)).stronglyMeasurable
  have hFc : ∀ᵐ p ∂P, Continuous (fun t => qF t p) := by
    have hc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) := hqc
    exact ae_of_ae_map measurable_embedPath.aemeasurable (hMap.symm ▸ hc)
  have hFB : ∀ᵐ p ∂P, ∀ r ≤ boundedClosedExitTime qF T p,
      ∀ k, ‖(p r).val k‖ ≤ (C : ℝ) := by
    have hb : ∀ᵐ p ∂μ, ∀ r ≤ τ p, ∀ k < n + 1, ‖(particles (p r)).val k‖ ≤ (C : ℝ) := hBound
    have hpull := ae_of_ae_map measurable_embedPath.aemeasurable (hMap.symm ▸ hb)
    filter_upwards [hpull] with p hp r hr k
    have h := hp r hr k.val k.isLt
    rwa [particle_embedPath_at_finite] at h
  let fi : Fin (n + 1) := ⟨i,hi⟩
  let fj : Fin (n + 1) := ⟨j,hj⟩
  have hFinite := finiteSystem_stopped_residuals_setIntegral_eq F n x qF hFa hFc T C hFB fi fj
  have hτ : AEMeasurable τ μ := aemeasurable_boundedClosedExitTime pathFiltration q hqa hqc T
  have ht (t : Time) : AEMeasurable (fun p => (min t (τ p),p)) μ :=
    (aemeasurable_const.min hτ).prodMk measurable_id.aemeasurable
  have hUa (t : Time) : AEMeasurable (U t) μ :=
    (measurable_uncurry_finiteEmbeddedResidual η n i).comp_aemeasurable (ht t)
  have hVa (t : Time) : AEMeasurable (V t) μ :=
    ((hUa t).mul ((measurable_uncurry_finiteEmbeddedResidual η n j).comp_aemeasurable (ht t))).sub
      ((measurable_uncurry_enhancedParticleBracket i j).comp_aemeasurable (ht t))
  have hU (t : Time) (p : Path (WFin (n + 1))) :
      U t (embedPath p) = stoppedFiniteParticleResidual η fi qF T t p :=
    finiteEmbeddedResidual_embedPath η n fi _ p
  have hV (t : Time) (p : Path (WFin (n + 1))) :
      V t (embedPath p) = stoppedFiniteParticleResidualProduct η fi fj qF T t p := by
    let s := min t (τ (embedPath p))
    change finiteEmbeddedResidual η n fi.val s (embedPath p) *
      finiteEmbeddedResidual η n fj.val s (embedPath p) - enhancedParticleBracket fi.val fj.val s (embedPath p) =
      finiteParticleResidual η fi s p * finiteParticleResidual η fj s p - finiteParticleBracket fi fj s p
    simp only [finiteEmbeddedResidual_embedPath,enhancedParticleBracket_embedPath]
  have hUa' (t : Time) : AEStronglyMeasurable (U t) (P.map embedPath) := by
    rw [hMap]
    exact (hUa t).aestronglyMeasurable
  have hVa' (t : Time) : AEStronglyMeasurable (V t) (P.map embedPath) := by
    rw [hMap]
    exact (hVa t).aestronglyMeasurable
  have hu := embedded_stopped_past_identities_of_pullback P U hUa' _ hU hFinite.1.1 hFinite.1.2
  have hv := embedded_stopped_past_identities_of_pullback P V hVa' _ hV hFinite.2.1 hFinite.2.2
  rw [hMap] at hu hv
  exact ⟨hu,hv⟩

end ISDE
