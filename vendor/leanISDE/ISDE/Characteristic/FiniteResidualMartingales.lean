import ISDE.Characteristic.FiniteDriverStoppedCovariation
import ISDE.Finite.CanonicalFiniteBrownianBasis
import ISDE.Finite.DyadicParticleIto
import ISDE.Finite.ParticleDriftPrimitive
import ISDE.Finite.StrictDoobCompactExit

/-! The exact finite residual and cross-variation identities used in §4.2
of arXiv:2408.00717v2. The filtration in the conclusion is that of the
state path alone. The proof uses the actual Brownian witnesses of (10). -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The canonical quadratic covariation compensator in scaled coordinates. -/
noncomputable def finiteParticleBracket (i j : Fin N) (t : Time) (p : Path (WFin N)) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), if i = j then (p r.toNNReal).val i * (p r.toNNReal).val j else 0

/-- The literal residual at the clock stopped by the raw closed exit. -/
noncomputable def stoppedFiniteParticleResidual (η : ℝ) (i : Fin N)
    (q : Time → Path (WFin N) → ℝ) (T t : Time) (p : Path (WFin N)) : ℝ :=
  finiteParticleResidual η i (min t (boundedClosedExitTime q T p)) p

/-- The product of the two literal stopped residuals minus their bracket. -/
noncomputable def stoppedFiniteParticleResidualProduct (η : ℝ) (i j : Fin N)
    (q : Time → Path (WFin N) → ℝ) (T t : Time) (p : Path (WFin N)) : ℝ :=
  stoppedFiniteParticleResidual η i q T t p * stoppedFiniteParticleResidual η j q T t p -
    finiteParticleBracket i j (min t (boundedClosedExitTime q T p)) p

private theorem measurable_uncurry_particleCoordinate (i : Fin N) :
    Measurable (fun z : Path (WFin N) × Time => (z.1 z.2).val i) := by
  have he : Continuous (fun z : Path (WFin N) × Time => z.1 z.2) := continuous_eval
  exact ((continuous_apply i).comp (continuous_subtype_val.comp he)).measurable

private theorem measurable_uncurry_pathTimePrimitive
    (g : Path (WFin N) → ℝ → ℝ) (hg : Measurable (uncurry g)) :
    Measurable (fun z : Time × Path (WFin N) => ∫ r in (0 : ℝ)..(z.1 : ℝ), g z.2 r) := by
  let A : Set ((Time × Path (WFin N)) × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (z.1.1 : ℝ)}
  have ht : Measurable (fun z : (Time × Path (WFin N)) × ℝ => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ht)
  let H := A.indicator (fun z : (Time × Path (WFin N)) × ℝ => g z.1.2 z.2)
  have hm : Measurable H :=
    (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator hA
  have hI : Measurable (fun z => ∫ r, H (z,r)) := hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (z : Time × Path (WFin N)) :
      (∫ r in (0 : ℝ)..(z.1 : ℝ), g z.2 r) = ∫ r, H (z,r) := by
    rw [intervalIntegral.integral_of_le z.1.coe_nonneg,← integral_indicator measurableSet_Ioc]
    rfl
  simpa only [← he] using hI

/-- The literal residual is measurable jointly in the evaluation time and path. -/
theorem measurable_uncurry_finiteParticleResidual (η : ℝ) (i : Fin N) :
    Measurable (uncurry (finiteParticleResidual η i)) := by
  have h1 : Measurable (fun z : Time × Path (WFin N) => (z.2 z.1).val i) :=
    (measurable_uncurry_particleCoordinate i).comp (measurable_snd.prodMk measurable_fst)
  have h0 : Measurable (fun z : Time × Path (WFin N) => (z.2 0).val i) :=
    (measurable_uncurry_particleCoordinate i).comp (measurable_snd.prodMk measurable_const)
  exact (h1.sub h0).sub (measurable_uncurry_pathTimePrimitive (finiteDriftRate η i)
    (measurable_uncurry_finiteDriftRate η i))

/-- The pathwise bracket is jointly measurable. -/
theorem measurable_uncurry_finiteParticleBracket (i j : Fin N) :
    Measurable (uncurry (finiteParticleBracket i j)) := by
  refine measurable_uncurry_pathTimePrimitive
    (fun p r => if i = j then (p r.toNNReal).val i * (p r.toNNReal).val j else 0) ?_
  change Measurable (fun z : Path (WFin N) × ℝ =>
    if i = j then (z.1 z.2.toNNReal).val i * (z.1 z.2.toNNReal).val j else 0)
  by_cases hij : i = j
  · have hm (k : Fin N) : Measurable (fun z : Path (WFin N) × ℝ => (z.1 z.2.toNNReal).val k) :=
      (measurable_uncurry_particleCoordinate k).comp
        (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
    simp only [ite_eq_left hij]
    exact (hm i).mul (hm j)
  · simp only [ite_eq_right hij]
    exact measurable_const

private theorem aemeasurable_stoppedFiniteParticleResidual {ν : ProbabilityMeasure (Path (WFin N))}
    (η : ℝ) (i : Fin N) (q : Time → Path (WFin N) → ℝ)
    (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂ν.toMeasure, Continuous (fun r => q r p)) (T t : Time) :
    AEMeasurable (stoppedFiniteParticleResidual η i q T t) ν.toMeasure := by
  have hτ := aemeasurable_boundedClosedExitTime pathFiltration q hqa hqc T
  exact (measurable_uncurry_finiteParticleResidual η i).comp_aemeasurable
    ((aemeasurable_const.min hτ).prodMk measurable_id.aemeasurable)

private theorem aemeasurable_stoppedFiniteParticleResidualProduct {ν : ProbabilityMeasure (Path (WFin N))}
    (η : ℝ) (i j : Fin N) (q : Time → Path (WFin N) → ℝ)
    (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂ν.toMeasure, Continuous (fun r => q r p)) (T t : Time) :
    AEMeasurable (stoppedFiniteParticleResidualProduct η i j q T t) ν.toMeasure := by
  have hτ := aemeasurable_boundedClosedExitTime pathFiltration q hqa hqc T
  have hB := (measurable_uncurry_finiteParticleBracket i j).comp_aemeasurable
    ((aemeasurable_const (b := t) |>.min hτ).prodMk measurable_id.aemeasurable)
  exact ((aemeasurable_stoppedFiniteParticleResidual η i q hqa hqc T t).mul
    (aemeasurable_stoppedFiniteParticleResidual η j q hqa hqc T t)).sub hB

private theorem measurable_fst_jointNatural_past (hY : ∀ t, StronglyMeasurable (jointParticleEvaluation (N := N) t))
    (s : Time) : @Measurable (JointParticlePath N) (Path (WFin N))
      ((Filtration.natural jointParticleEvaluation hY) s) (pathFiltration s) Prod.fst := by
  rw [measurable_iff_comap_le, pathFiltration, Filtration.natural_eq_comap, MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (fun (w : JointParticlePath N) (r : Iic s) => w.1 r) inferInstance ≤
    (Filtration.natural jointParticleEvaluation hY) s
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro r
  exact (((Filtration.stronglyAdapted_natural hY) r).mono
    ((Filtration.natural jointParticleEvaluation hY).mono r.property)).measurable.fst.comap_le

private theorem transport_stopped_past_identities {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : ProbabilityMeasure (Path (WFin N))}
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (V : Ω → Path (WFin N)) (hV : Measurable V) (hMap : P.map V = ν.toMeasure)
    (hPast : ∀ s, @Measurable Ω (Path (WFin N)) (ℱ s) (pathFiltration s) V)
    (R : Time → Path (WFin N) → ℝ) (hRa : ∀ t, AEStronglyMeasurable (R t) ν.toMeasure)
    (U : Time → Ω → ℝ) (hRep : ∀ t, R t ∘ V =ᵐ[P] U t)
    (hInt : ∀ t, Integrable (U t) P)
    (hEq : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ w in A, U t w ∂P) = ∫ w in A, U s w ∂P) :
    (∀ t, Integrable (R t) ν.toMeasure) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path (WFin N)), MeasurableSet[pathFiltration s] A →
        (∫ p in A, R t p ∂ν.toMeasure) = ∫ p in A, R s p ∂ν.toMeasure := by
  have hRa' (t : Time) : AEStronglyMeasurable (R t) (P.map V) := hMap.symm ▸ hRa t
  refine ⟨fun t => hMap ▸ (integrable_map_measure (hRa' t) hV.aemeasurable).mpr
    ((hInt t).congr (hRep t).symm), ?_⟩
  intro s t hst A hA
  have hAm : MeasurableSet A := (pathFiltration.le s) _ hA
  rw [← hMap, setIntegral_map hAm (hRa' t) hV.aemeasurable,
    setIntegral_map hAm (hRa' s) hV.aemeasurable]
  have ht := integral_congr_ae (ae_restrict_of_ae (s := V ⁻¹' A) (hRep t))
  have hs := integral_congr_ae (ae_restrict_of_ae (s := V ⁻¹' A) (hRep s))
  exact ht.trans ((hEq s t hst _ (hPast s hA)).trans hs.symm)

/-- The finite first-order and pair-compensated residuals retain their
past-event expectations under a bounded raw closed exit. The state law
must solve (10), and the coordinate bound is only needed through the exit. -/
theorem finiteParticleResidual_stopped_compensated_setIntegral_eq {η : ℝ}
    {ν : ProbabilityMeasure (Path (WFin N))}
    (hS : SolvesSDE (fun i (x : WFin N) => x.val i) (finiteDrift η) ν)
    (q : Time → Path (WFin N) → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂ν.toMeasure, Continuous (fun t => q t p)) (T C : Time)
    (hBound : ∀ᵐ p ∂ν.toMeasure, ∀ r ≤ boundedClosedExitTime q T p,
      ∀ k, ‖(p r).val k‖ ≤ (C : ℝ)) (i j : Fin N) :
    let U := stoppedFiniteParticleResidual η i q T
    let V := stoppedFiniteParticleResidualProduct η i j q T
    ((∀ t, Integrable (U t) ν.toMeasure) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path (WFin N)), MeasurableSet[pathFiltration s] A →
        (∫ p in A, U t p ∂ν.toMeasure) = ∫ p in A, U s p ∂ν.toMeasure) ∧
    ((∀ t, Integrable (V t) ν.toMeasure) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path (WFin N)), MeasurableSet[pathFiltration s] A →
        (∫ p in A, V t p ∂ν.toMeasure) = ∫ p in A, V s p ∂ν.toMeasure) := by
  rcases hS with ⟨μ,hμ,hY,hB,J,_,hJlim,hEq⟩
  let Ω := JointParticlePath N
  let P : Measure Ω := μ.toMeasure
  let ℱ := Filtration.natural (jointParticleEvaluation (N := N)) hY
  let D := brownianDriversSourceBasis (P := P) ℱ (fun i (w : Ω) => w.2 i) hB
  let K (k : Fin N) (t : Time) (w : Ω) : ℝ := (w.1 t).val k
  have hKa (k : Fin N) : StronglyAdapted ℱ (K k) := fun t =>
    (((continuous_apply k).comp continuous_subtype_val).comp continuous_fst).comp_stronglyMeasurable
      ((Filtration.stronglyAdapted_natural hY) t)
  have hKc (k : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => K k t w) :=
    Eventually.of_forall fun w => (continuous_apply k).comp (continuous_subtype_val.comp w.1.continuous)
  let I := diagonalCoordinateIto D K hKa hKc
  have hJactual (k : Fin N) : ∀ᵐ w ∂P, ∀ t, J k w t = I k t w := by
    have hAt (t : Time) : (fun w => J k w t) =ᵐ[P] I k t :=
      tendstoInMeasure_ae_unique (hJlim k t)
        (tendstoInMeasure_itoSum_continuousLocalIto D k (K k) (hKa k) (hKc k) t)
    have hIc : ∀ᵐ w ∂P, Continuous (fun t => I k t w) :=
      (continuousLocalIto_spec (D.brownian k) D.filtration (D.adapted k) (D.independent k)
        (K k) (hKa k) (hKc k)).2.1
    let d := TopologicalSpace.denseSeq Time
    filter_upwards [hIc,ae_all_iff.mpr (fun n => hAt (d n))] with w hw he
    exact congrFun ((TopologicalSpace.denseRange_denseSeq Time).equalizer (J k w).continuous hw (funext he))
  have hActual (k : Fin N) : ∀ᵐ w ∂P, ∀ t, finiteParticleResidual η k t w.1 = I k t w := by
    filter_upwards [hJactual k,hEq] with w hJw hEqw t
    rw [← hJw t]
    unfold finiteParticleResidual finiteDriftRate
    linarith only [(hEqw k t).2]
  have hMap : P.map (Prod.fst : Ω → Path (WFin N)) = ν.toMeasure := by
    have he := congrArg ProbabilityMeasure.toMeasure hμ
    simpa only [ProbabilityMeasure.toMeasure_map] using he
  let Q (t : Time) (w : Ω) := q t w.1
  have hQa : StronglyAdapted ℱ Q := fun t =>
    ((hqa t).measurable.comp (measurable_fst_jointNatural_past hY t)).stronglyMeasurable
  have hQc : ∀ᵐ w ∂P, Continuous (fun t => Q t w) :=
    ae_of_ae_map measurable_fst.aemeasurable (hMap.symm ▸ hqc)
  have hQB : ∀ᵐ w ∂P, ∀ r ≤ boundedClosedExitTime Q T w, ∀ k, ‖K k r w‖ ≤ (C : ℝ) :=
    ae_of_ae_map measurable_fst.aemeasurable (hMap.symm ▸ hBound)
  let U (t : Time) (w : Ω) := I i (min t (boundedClosedExitTime Q T w)) w
  let V (t : Time) (w : Ω) := U t w * I j (min t (boundedClosedExitTime Q T w)) w -
    diagonalCoordinateBracket K i j (min t (boundedClosedExitTime Q T w)) w
  have hU (t : Time) : stoppedFiniteParticleResidual η i q T t ∘ (Prod.fst : Ω → Path (WFin N)) =ᵐ[P] U t :=
    (hActual i).mono fun w hw => hw (min t (boundedClosedExitTime Q T w))
  have hV (t : Time) : stoppedFiniteParticleResidualProduct η i j q T t ∘
      (Prod.fst : Ω → Path (WFin N)) =ᵐ[P] V t := by
    filter_upwards [hActual i,hActual j] with w hi hj
    let s := min t (boundedClosedExitTime Q T w)
    change finiteParticleResidual η i s w.1 * finiteParticleResidual η j s w.1 -
        diagonalCoordinateBracket K i j s w = I i s w * I j s w - diagonalCoordinateBracket K i j s w
    rw [hi s,hj s]
  obtain ⟨⟨hUi,hUeq⟩,⟨hVi,hVeq⟩⟩ :=
    diagonalCoordinateIto_stopped_compensated_setIntegral_eq D K hKa hKc Q hQa hQc T C hQB i j
  exact ⟨transport_stopped_past_identities ℱ Prod.fst measurable_fst hMap
      (measurable_fst_jointNatural_past hY) (stoppedFiniteParticleResidual η i q T)
      (fun t => (aemeasurable_stoppedFiniteParticleResidual η i q hqa hqc T t).aestronglyMeasurable)
      U hU hUi hUeq,
    transport_stopped_past_identities ℱ Prod.fst measurable_fst hMap
      (measurable_fst_jointNatural_past hY) (stoppedFiniteParticleResidualProduct η i j q T)
      (fun t => (aemeasurable_stoppedFiniteParticleResidualProduct η i j q hqa hqc T t).aestronglyMeasurable)
      V hV hVi hVeq⟩



theorem finiteSystem_stopped_residuals_setIntegral_eq {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n + 1))
    (q : Time → Path (WFin (n + 1)) → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂(F.law n x).toMeasure, Continuous (fun t => q t p)) (T C : Time)
    (hBound : ∀ᵐ p ∂(F.law n x).toMeasure, ∀ r ≤ boundedClosedExitTime q T p,
      ∀ k, ‖(p r).val k‖ ≤ (C : ℝ)) (i j : Fin (n + 1)) :
    let ν := (F.law n x).toMeasure
    let U := stoppedFiniteParticleResidual η i q T
    let V := stoppedFiniteParticleResidualProduct η i j q T
    ((∀ t, Integrable (U t) ν) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path (WFin (n + 1))), MeasurableSet[pathFiltration s] A →
        (∫ p in A, U t p ∂ν) = ∫ p in A, U s p ∂ν) ∧
    ((∀ t, Integrable (V t) ν) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path (WFin (n + 1))), MeasurableSet[pathFiltration s] A →
        (∫ p in A, V t p ∂ν) = ∫ p in A, V s p ∂ν) :=
  finiteParticleResidual_stopped_compensated_setIntegral_eq (F.spec n x).2 q hqa hqc T C hBound i j

end ISDE.Finite
