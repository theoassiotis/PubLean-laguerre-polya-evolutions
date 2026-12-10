import ISDE.Finite.SymmetricCoreMartingaleLimit
import ISDE.Finite.MatrixFinitePathMarkov
import ISDE.Intertwiners.CanonicalObservationLaws

/-! Existence for the exact symmetric martingale problem in Proposition
3.7, from the physical closed-chamber path law and its Dynkin identity. -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Interval NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

set_option maxHeartbeats 1400000 in
private theorem martingale_canonical_compensatedC0 {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E] [MetrizableSpace E]
    {P : MarkovSemigroup E} {μ : Measure (Path E)} [IsProbabilityMeasure μ]
    (hF : IsFeller P) (hMarkov : MarkovOnPathPast P μ) (v g : C₀(E,ℝ))
    (hDyn : ∀ (t : Time) x, hF.operator t v x = v x +
      ∫ r in Ioc (0:ℝ) (t:ℝ), hF.operator r.toNNReal g x) :
    Martingale (fun t (p : Path E) => v (p t) - v (p 0) - ∫ r in (0:ℝ)..(t:ℝ), g (p r.toNNReal))
      pathFiltration μ := by
  let X (t : Time) (p : Path E) := p t
  let G (t : Time) (p : Path E) := g (p t)
  let J (t : Time) (p : Path E) := ∫ r in (0:ℝ)..(t:ℝ), g (p r.toNNReal)
  have hXa : StronglyAdapted pathFiltration X :=
    Filtration.stronglyAdapted_natural fun t => (ContinuousMap.measurable_eval (Y := E) t).stronglyMeasurable
  have hVa : StronglyAdapted pathFiltration (fun t p => v (X t p)) := fun t =>
    v.continuous.comp_stronglyMeasurable (hXa t)
  have hGa : StronglyAdapted pathFiltration G := fun t => g.continuous.comp_stronglyMeasurable (hXa t)
  have hJ : J = adaptedTimePrimitive G := by
    funext t p
    exact (intervalIntegral.integral_of_le t.coe_nonneg).trans
      (adaptedTimePrimitive_eq_integral G p (g.continuous.comp p.continuous) t).symm
  have hJa : StronglyAdapted pathFiltration J := hJ ▸ adaptedTimePrimitive_stronglyAdapted _ G hGa
  have hVint (t : Time) : Integrable (fun p : Path E => v (p t)) μ :=
    (integrable_const ‖v.toBCF‖).mono' (((hVa t).mono (pathFiltration.le t)).aestronglyMeasurable)
      (Eventually.of_forall fun p => v.toBCF.norm_coe_le_norm (p t))
  have hJint (t : Time) : Integrable (J t) μ := by
    refine (integrable_const (‖g.toBCF‖*(t:ℝ))).mono'
      (((hJa t).mono (pathFiltration.le t)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
      (C := ‖g.toBCF‖) (f := fun r : ℝ => g (p r.toNNReal)) (fun r _ => g.toBCF.norm_coe_le_norm (p r.toNNReal))
    simpa only [J,sub_zero,abs_of_nonneg t.coe_nonneg] using h
  apply martingale_of_setIntegral_eq pathFiltration _ (fun t =>
      ((hVa t).sub ((hVa 0).mono (pathFiltration.mono zero_le))).sub (hJa t))
    (fun t => ((hVint t).sub (hVint 0)).sub (hJint t))
  intro s t hst A hA
  let d : Time := t-s
  have hsd : s+d=t := add_tsub_cancel_of_le hst
  have hsdr : (s:ℝ)+(d:ℝ)=(t:ℝ) := congrArg (fun u : Time => (u:ℝ)) hsd
  let mT : Measure ℝ := volume.restrict (Ioc (0:ℝ) (d:ℝ))
  let Q := μ.restrict A
  let u (p : Path E) (r : ℝ) := g (p (s+r.toNNReal))
  let w (p : Path E) (r : ℝ) := hF.operator r.toNNReal g (p s)
  have hu : Continuous (uncurry u) := g.continuous.comp (continuous_eval.comp
    (continuous_fst.prodMk ((continuous_real_toNNReal.comp continuous_snd).const_add s)))
  have hw : Continuous (uncurry w) := (continuous_eval : Continuous (fun q : (E →ᵇ ℝ) × E => q.1 q.2)).comp
    (((ZeroAtInftyContinuousMap.isometry_toBCF : Isometry (ZeroAtInftyContinuousMap.toBCF : C₀(E,ℝ) → E →ᵇ ℝ)).continuous.comp
      ((hF.continuous_operator g).comp (continuous_real_toNNReal.comp continuous_snd))).prodMk
        ((continuous_eval_const s).comp continuous_fst))
  have huI : Integrable (uncurry u) (Q.prod mT) := (integrable_const ‖g‖).mono'
    hu.measurable.aestronglyMeasurable (Eventually.of_forall fun p => g.toBCF.norm_coe_le_norm _)
  have hwI : Integrable (uncurry w) (Q.prod mT) := (integrable_const ‖g‖).mono'
    hw.measurable.aestronglyMeasurable (Eventually.of_forall fun p =>
      ((hF.operator p.2.toNNReal g).toBCF.norm_coe_le_norm _).trans (hF.norm_operator_apply_le _ _))
  have hMean (r : ℝ) : ∫ p, u p r ∂Q = ∫ p, w p r ∂Q := by
    have h := markovOnPathPast_integral hMarkov s r.toNNReal A hA g.toBCF
    simp_rw [w, hF.operator_apply]
    exact h
  have hI : (∫ p, (∫ r, u p r ∂mT) ∂Q) = ∫ p, (∫ r, w p r ∂mT) ∂Q := by
    rw [integral_integral_swap huI, integral_integral_swap hwI]
    exact integral_congr_ae (Eventually.of_forall hMean)
  have hShift (p : Path E) : ∫ r, u p r ∂mT = J t p - J s p := by
    have hcont : Continuous (fun r : ℝ => g (p r.toNNReal)) :=
      g.continuous.comp (p.continuous.comp continuous_real_toNNReal)
    have hpart := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (s:ℝ)) (hcont.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
    have h := intervalIntegral.integral_comp_add_right (f := fun r : ℝ => g (p r.toNNReal))
      (a := 0) (b := (d:ℝ)) (s:ℝ)
    rw [zero_add, add_comm (d:ℝ) (s:ℝ), hsdr, intervalIntegral.integral_of_le d.coe_nonneg] at h
    have he : ∫ r, u p r ∂mT = ∫ r in Ioc (0:ℝ) (d:ℝ), g (p (r+(s:ℝ)).toNNReal) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      simp only [u, Real.toNNReal_add hr.1.le s.coe_nonneg, Real.toNNReal_coe, add_comm]
    change _ = (∫ r in (0:ℝ)..(t:ℝ), g (p r.toNNReal)) - ∫ r in (0:ℝ)..(s:ℝ), g (p r.toNNReal)
    rw [he,h]
    linarith
  have hV := markovOnPathPast_integral hMarkov s d A hA v.toBCF
  rw [hsd] at hV
  change (∫ p, v (p t) ∂Q) = ∫ p, (∫ y, v y ∂P.kernel d (p s)) ∂Q at hV
  simp_rw [← hF.operator_apply, hDyn d, ← show ∀ p : Path E,
    (∫ r, w p r ∂mT) = ∫ r in Ioc (0:ℝ) (d:ℝ), hF.operator r.toNNReal g (p s) from fun _ => rfl] at hV
  have hVr (a : Time) : Integrable (fun p : Path E => v (p a)) Q := (hVint a).integrableOn
  have hJr (a : Time) : Integrable (J a) Q := (hJint a).integrableOn
  have hwInt : Integrable (fun p => ∫ r, w p r ∂mT) Q := hwI.integral_prod_left
  rw [integral_add (hVr s) hwInt, ← hI] at hV
  simp_rw [hShift] at hV
  rw [integral_sub (hJr t) (hJr s)] at hV
  change (∫ p, v (p t) - v (p 0) - J t p ∂Q) = ∫ p, v (p s) - v (p 0) - J s p ∂Q
  have hSplit (a : Time) : (∫ p, v (p a) - v (p 0) - J a p ∂Q) =
      (∫ p, v (p a) ∂Q) - (∫ p, v (p 0) ∂Q) - ∫ p, J a p ∂Q := by
    have he := integral_sub ((hVr a).sub (hVr 0)) (hJr a)
    simp only [Pi.sub_apply] at he
    rw [integral_sub (hVr a) (hVr 0)] at he
    exact he
  rw [hSplit t,hSplit s]
  linarith

/-- The actual canonical continuous spectral path from any closed start
solves the symmetric martingale problem used in the paper's core proof. -/
theorem isFiniteSymmetricMartingaleProblem_finiteMatrixSpectralPath (η : ℝ) (x : WFin N) :
    IsFiniteSymmetricMartingaleProblem η x (pointLaw (finiteMatrixSpectralPathFamily η N) x) := by
  refine ⟨ProbabilityMeasure.toMeasure_injective ((finiteMatrixSpectralPathFamily η N).starts x),?_⟩
  intro f hf hK hsym
  let v := finiteSymmetricTestC0 f hf.continuous hK
  let g := symmetricGeneratorC0 η f (hf.of_le (by simp)) hsym hK
  have hP := (markovOnPathPast_iff_events _ _).mpr (finiteMatrixSpectralPathKernel_onPastEvent η x)
  refine martingale_canonical_compensatedC0 (isFeller_finiteMatrixEigenvalueSemigroup η N) hP v g ?_
  intro t y
  simp_rw [(isFeller_finiteMatrixEigenvalueSemigroup η N).operator_apply]
  exact finiteMatrixEigenvalueSemigroup_dynkin_symmetric η y t hf hsym hK

end ISDE.Finite
