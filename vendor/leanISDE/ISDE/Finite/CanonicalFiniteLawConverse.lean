import ISDE.Finite.CanonicalFiniteBrownianBasis
import ISDE.Finite.ClosedParticleStrongExistence
import ISDE.Finite.DyadicParticleIto
import ISDE.Finite.SymmetricGenerator
import MatrixBougerol.MultiplicativeAdjointDynamics

/-! Recovering equation (4) from the literal joint-path specification of
(10), and uniqueness of the prescribed finite path law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeAdjointDynamics (continuousLocalIto_const_mul)

variable {N : ℕ}

private noncomputable def rankMultiple (p : WFin N) : WFin N :=
  ⟨fun i => (N:ℝ) * p.val i,fun _ _ h => mul_le_mul_of_nonneg_left (p.property.1 h) (by positivity),
    fun i => mul_nonneg (by positivity) (p.property.2 i)⟩

private theorem scale_rankMultiple (hN : 0 < N) (p : WFin N) : scaleFiniteRow (rankMultiple p) = p := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Subtype.ext
  funext i
  change (N:ℝ) * p.val i / (N:ℝ) = p.val i
  rw [mul_comm,mul_div_cancel_right₀ _ hn]

private theorem rankMultiple_scale (hN : 0 < N) (p : WFin N) : rankMultiple (scaleFiniteRow p) = p := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Subtype.ext
  funext i
  change (N:ℝ) * (p.val i / (N:ℝ)) = p.val i
  rw [mul_comm,div_mul_cancel₀ _ hn]

private theorem unscaledDrift_rankMultiple (hN : 0 < N) (η : ℝ) (p : WFin N) (i : Fin N) :
    unscaledInteractingDrift η (rankMultiple p).val i = (N:ℝ) * finiteDrift η i p := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := finiteDrift_scaleFiniteRow η (rankMultiple p) i
  rw [scale_rankMultiple hN p] at h
  rw [h,mul_comm,div_mul_cancel₀ _ hn]

private theorem intervalIntegrable_on_real_clock (b : Time → ℝ)
    (h : ∀ t : Time, IntervalIntegrable (fun r : ℝ => b r.toNNReal) volume 0 (t:ℝ)) (a c : ℝ) :
    IntervalIntegrable (fun r : ℝ => b r.toNNReal) volume a c := by
  have h₀ (v : ℝ) : IntervalIntegrable (fun r : ℝ => b r.toNNReal) volume 0 v := by
    by_cases hv : 0 ≤ v
    · simpa only [Real.coe_toNNReal _ hv] using h v.toNNReal
    · have hv' : v ≤ 0 := (not_le.mp hv).le
      apply IntervalIntegrable.symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv']
      have hc : IntegrableOn (fun _ : ℝ => b 0) (Ioc v 0) := (continuous_const.intervalIntegrable v 0).1
      apply hc.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [Real.toNNReal_eq_zero.mpr hr.2]
  exact (h₀ a).symm.trans (h₀ c)

set_option maxHeartbeats 2000000 in



theorem IsFiniteLaw.toMeasure_eq_scaled_finiteMatrixSpectralPathKernel
    (hN : 0 < N) (η : ℝ) (x y : WFin N) (hy : scaleFiniteRow y = x)
    (ν : ProbabilityMeasure (Path (WFin N))) (hν : IsFiniteLaw η x ν) :
    ν.toMeasure = (finiteMatrixSpectralPathKernel η N y).map
      (fun p : Path (WFin N) => (⟨scaleFiniteRow,continuous_scaleFiniteRow⟩ : C(WFin N,WFin N)).comp p) := by
  rcases hν.2 with ⟨μ,hμ,hY,hB,J,hJ,hJlim,hEq⟩
  let Ω := Path (WFin N) × (Fin N → Path ℝ)
  let P : Measure Ω := μ.toMeasure
  let Y (t : Time) (w : Ω) := (w.1 t,fun i : Fin N => w.2 i t)
  let F := Filtration.natural Y hY
  let D := brownianDriversSourceBasis (P := P) F (fun i w => w.2 i) hB
  let X (t : Time) (w : Ω) := (w.1 t).val
  have hXa : StronglyAdapted D.filtration X := fun t =>
    (continuous_subtype_val.comp continuous_fst).comp_stronglyMeasurable ((Filtration.stronglyAdapted_natural hY) t)
  have hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w) :=
    Eventually.of_forall fun w => continuous_subtype_val.comp w.1.continuous
  have hJactual (i : Fin N) : ∀ᵐ w ∂P, ∀ t,
      J i w t = unscaledParticleLocalIto D X hXa hXc i t w := by
    let K (t : Time) (w : Ω) := X t w i
    have hKa : StronglyAdapted D.filtration K := fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
    have hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) := hXc.mono fun _ h => (continuous_apply i).comp h
    have hAt (t : Time) : (fun w => J i w t) =ᵐ[P] unscaledParticleLocalIto D X hXa hXc i t :=
      tendstoInMeasure_ae_unique (hJlim i t) (tendstoInMeasure_itoSum_continuousLocalIto D i K hKa hKc t)
    have hCont : ∀ᵐ w ∂P, Continuous (fun t => unscaledParticleLocalIto D X hXa hXc i t w) :=
      (continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i) K hKa hKc).2.1
    let d := TopologicalSpace.denseSeq Time
    filter_upwards [hCont,ae_all_iff.mpr (fun n => hAt (d n))] with w hw he
    exact congrFun ((TopologicalSpace.denseRange_denseSeq Time).equalizer (J i w).continuous hw (funext he))
  let U (t : Time) (w : Ω) := (rankMultiple (w.1 t)).val
  have hUform (t : Time) (w : Ω) (i : Fin N) : U t w i = (N:ℝ) * X t w i := rfl
  have hMul : Continuous (fun z : Fin N → ℝ => fun i => (N:ℝ) * z i) :=
    continuous_pi fun i => (continuous_apply i : Continuous (fun z : Fin N → ℝ => z i)).const_mul (N:ℝ)
  have hUa : StronglyAdapted D.filtration U := fun t => hMul.comp_stronglyMeasurable (hXa t)
  have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) := hXc.mono fun _ h => hMul.comp h
  have hUIto (i : Fin N) : ∀ᵐ w ∂P, ∀ t,
      unscaledParticleLocalIto D U hUa hUc i t w = (N:ℝ) * unscaledParticleLocalIto D X hXa hXc i t w :=
    continuousLocalIto_const_mul (D.brownian i) D.filtration (D.adapted i) (D.independent i) (N:ℝ)
      (fun t w => X t w i) (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
      (hXc.mono fun _ h => (continuous_apply i).comp h)
  have hUdrift (w : Ω) (i : Fin N) (t : Time) : unscaledInteractingDrift η (U t w) i =
      (N:ℝ) * finiteDrift η i (w.1 t) := unscaledDrift_rankMultiple hN η _ i
  have hUI : AEUnscaledParticleDriftIntegrable (P := P) η U := by
    filter_upwards [hEq] with w hw i a b
    apply intervalIntegrable_on_real_clock (fun t => unscaledInteractingDrift η (U t w) i) _ a b
    intro t
    simp_rw [hUdrift]
    exact (hw i t).1.const_mul (N:ℝ)
  have hUE : AEUnscaledParticleEquation D η U hUa hUc := by
    filter_upwards [hEq,ae_all_iff.mpr hJactual,ae_all_iff.mpr hUIto] with w hw hJw hIw t i
    rw [hUform, hUform, hIw i t, ← hJw i t]
    simp_rw [hUdrift]
    rw [← intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_const_mul]
    have he := congrArg (fun r : ℝ => (N:ℝ) * r) (hw i t).2
    simp only [mul_add] at he
    exact he.trans (by ring)
  have hνμ : (μ.toMeasure).map Prod.fst = ν.toMeasure := congrArg ProbabilityMeasure.toMeasure hμ
  have hStrictOpen : IsOpen {p : WFin N | StrictAnti p.val} := by
    unfold StrictAnti
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply j).comp continuous_subtype_val) ((continuous_apply i).comp continuous_subtype_val)
  have hGoodMeas : MeasurableSet {p : Path (WFin N) | p 0 = x ∧ ∀ t > 0, StrictAnti (p t).val} :=
    ((isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).inter
      (measurableSet_pathStaysIn_open_positive_times hStrictOpen)
  have hGood : ∀ᵐ w ∂P, w.1 0 = x ∧ ∀ t > 0, StrictAnti (w.1 t).val := by
    apply (ae_map_iff measurable_fst.aemeasurable hGoodMeas).mp
    change ∀ᵐ p ∂μ.toMeasure.map Prod.fst, p 0 = x ∧ ∀ t > 0, StrictAnti (p t).val
    rw [hνμ]
    exact hν.1.mono fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨S,V,hV,hVS,hLaw⟩ := exists_closedParticleSolution_onBasis D
    (brownianDriversSourceBasis_independent_paths F (fun i w => w.2 i) hB) η y
  have hSame0 : U 0 =ᵐ[P] S.X 0 := by
    filter_upwards [hGood,S.initial] with w hw hs
    change (rankMultiple (w.1 0)).val = _
    rw [hw.1,← hy,rankMultiple_scale hN,hs]
  have hSameStrict : ∀ᵐ w ∂P, ∀ t > 0, StrictAnti (U t w) ∧ StrictAnti (S.X t w) := by
    filter_upwards [hGood,S.strict] with w hw hS t ht
    refine ⟨?_,(hS t ht).1⟩
    intro i j hij
    exact mul_lt_mul_of_pos_left (hw.2 t ht hij) (by exact_mod_cast hN)
  have hSame := particle_pathwise_unique_of_strict_positive_times D U S.X hUa S.adapted hUc S.continuous
    η hUI S.drift_integrable hUE S.equation hSameStrict hSame0
  let rescale (p : Path (WFin N)) := (⟨scaleFiniteRow,continuous_scaleFiniteRow⟩ : C(WFin N,WFin N)).comp p
  have hm : Measurable rescale := ContinuousMap.measurable_iff_eval.mpr fun t =>
    continuous_scaleFiniteRow.measurable.comp (ContinuousMap.measurable_eval t)
  have hRescale : (Prod.fst : Ω → Path (WFin N)) =ᵐ[P] rescale ∘ V := by
    filter_upwards [hVS,hSame] with w hVw hSw
    apply ContinuousMap.ext
    intro t
    change w.1 t = scaleFiniteRow (V w t)
    have he : V w t = rankMultiple (w.1 t) := Subtype.ext ((hVw t).trans (hSw t).symm)
    rw [he,scale_rankMultiple hN]
  calc
    ν.toMeasure = P.map Prod.fst := hνμ.symm
    _ = P.map (rescale ∘ V) := Measure.map_congr hRescale
    _ = (finiteMatrixSpectralPathKernel η N y).map rescale := by rw [← Measure.map_map hm hV,hLaw]

end ISDE.Finite
