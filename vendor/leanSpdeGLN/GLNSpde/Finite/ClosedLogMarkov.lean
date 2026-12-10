module

public import GLNSpde.Finite.ClosedLogContinuity
public import GLNSpde.Stochastic.PathMartingaleTest
public import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Closed logarithmic state-space path laws and the deterministic-time
Markov test identity obtained by strict approximation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical BoundedContinuousFunction
namespace GLNSpde
open Draft
variable {n : ℕ}

theorem isClosed_closedLogRowSet (n : ℕ) : IsClosed {a : Fin n → ℝ | Monotone a} := by
  change IsClosed {a : Fin n → ℝ | ∀ i j, i ≤ j → a i ≤ a j}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le (continuous_apply i) (continuous_apply j)

instance closedLogRow_complete (n : ℕ) : CompleteSpace (ClosedLogRow n) :=
  (isClosed_closedLogRowSet n).isComplete.completeSpace_coe

local instance closedLogCompactTimePrefix (s : Time) : CompactSpace (Iic s) := by
  apply isCompact_iff_compactSpace.mp
  rw [← Icc_bot]
  exact isCompact_Icc

theorem closedLogSolutionMap_monotone (θ : ℝ) (a : ClosedLogRow n) (w : LogRowPath n) (t : Time) :
    Monotone (closedLogSolutionMap θ a w t) := by
  by_cases hw : w ∈ closedLogNoiseSet θ a.val a.property
  · rw [closedLogSolutionMap, dite_eq_left hw]
    exact closedLogLimitPath_monotone θ a.val a.property ⟨w, hw⟩ t
  · rw [closedLogSolutionMap, dite_eq_right hw]
    exact a.property

def closedLogStateSolution (θ : ℝ) (a : ClosedLogRow n) (w : LogRowPath n) : Path (ClosedLogRow n) :=
  ⟨fun t => ⟨closedLogSolutionMap θ a w t, closedLogSolutionMap_monotone θ a w t⟩,
    (closedLogSolutionMap θ a w).continuous.subtype_mk _⟩

theorem closedLogStateSolution_measurable (θ : ℝ) (a : ClosedLogRow n) : Measurable (closedLogStateSolution θ a) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp (closedLogSolutionMap_measurable θ a)).subtype_mk

def closedLogStatePathLaw (θ : ℝ) (a : ClosedLogRow n) : PathLaw (ClosedLogRow n) :=
  ⟨(logWienerPathMeasure n).map (closedLogStateSolution θ a), by infer_instance⟩

def forgetClosedLogPath (p : Path (ClosedLogRow n)) : LogRowPath n :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(ClosedLogRow n, Fin n → ℝ)).comp p

theorem closedLogStatePathLaw_forget (θ : ℝ) (a : ClosedLogRow n) :
    (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).map forgetClosedLogPath =
      (closedLogPathProbability θ a.val a.property : Measure (LogRowPath n)) := by
  change ((logWienerPathMeasure n).map (closedLogStateSolution θ a)).map forgetClosedLogPath = _
  have hm : Measurable (forgetClosedLogPath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  rw [Measure.map_map hm (closedLogStateSolution_measurable θ a)]
  exact closedLogSolutionMap_law θ a

theorem closedLogStateSolution_tendsto {θ : ℝ} {a : ℕ → ClosedLogRow n} {c : ClosedLogRow n}
    (ha : Tendsto a atTop (𝓝 c)) {w : LogRowPath n}
    (hw : ∀ k, w ∈ closedLogNoiseSet θ (a k).val (a k).property)
    (hc : w ∈ closedLogNoiseSet θ c.val c.property) :
    Tendsto (fun k => closedLogStateSolution θ (a k) w) atTop (𝓝 (closedLogStateSolution θ c w)) := by
  let e : C(ClosedLogRow n, Fin n → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  apply (ContinuousMap.isEmbedding_postcomp e Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
  exact closedLogSolutionMap_tendsto ha hw hc

theorem continuous_closedLogStatePathLaw (θ : ℝ) (n : ℕ) : Continuous (closedLogStatePathLaw θ : ClosedLogRow n → _) := by
  rw [continuous_iff_seqContinuous]
  intro a c ha
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmean (b : ClosedLogRow n) :
      (∫ p, f p ∂(closedLogStatePathLaw θ b : Measure (Path (ClosedLogRow n)))) =
        ∫ w, f (closedLogStateSolution θ b w) ∂logWienerPathMeasure n :=
    integral_map (closedLogStateSolution_measurable θ b).aemeasurable f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun k => ∫ p, f p ∂(closedLogStatePathLaw θ (a k) : Measure (Path (ClosedLogRow n)))) atTop
    (𝓝 (∫ p, f p ∂(closedLogStatePathLaw θ c : Measure (Path (ClosedLogRow n)))))
  simp_rw [hmean]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (closedLogStateSolution_measurable θ (a k))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · filter_upwards [ae_all_iff.mpr (fun k => closedLogNoiseSet_full θ (a k).val (a k).property),
      closedLogNoiseSet_full θ c.val c.property] with w hw hc
    exact f.continuous.continuousAt.tendsto.comp (closedLogStateSolution_tendsto ha hw hc)

def strictToClosedLogRow (x : StrictY n) : ClosedLogRow n := ⟨x.val, x.property.monotone⟩

def strictToClosedLogPath (p : Path (StrictY n)) : Path (ClosedLogRow n) :=
  (⟨strictToClosedLogRow, continuous_subtype_val.subtype_mk _⟩ : C(StrictY n, ClosedLogRow n)).comp p

theorem closedLogStatePathLaw_eq_strict (θ : ℝ) (x : StrictY n) :
    closedLogStatePathLaw θ (strictToClosedLogRow x) = (strictLogPathLaw θ x).map strictToClosedLogPath := by
  apply ProbabilityMeasure.toMeasure_injective
  have he : MeasurableEmbedding (forgetClosedLogPath (n := n)) :=
    (ContinuousMap.continuous_postcomp _).measurable.measurableEmbedding
      (ContinuousMap.postcomp_injective _ Subtype.val_injective)
  apply he.map_injective
  rw [closedLogStatePathLaw_forget]
  change (closedLogPathProbability θ x.val x.property.monotone : Measure (LogRowPath n)) = _
  rw [closedLogPathProbability_eq_strict]
  change (strictLogPathMeasure θ x).map Subtype.val =
    (((strictLogPathMeasure θ x).map strictLogPath).map strictToClosedLogPath).map forgetClosedLogPath
  have hf : Measurable (forgetClosedLogPath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hg : Measurable (strictToClosedLogPath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  rw [Measure.map_map hf hg, Measure.map_map (hf.comp hg) strictLogPath_measurable]
  rfl

/-- The continuous terminal expectation at a closed logarithmic row. -/
def closedLogAction (θ : ℝ) (u : Time) (f : ClosedLogRow n →ᵇ ℝ) (a : ClosedLogRow n) : ℝ :=
  ∫ p, f (p u) ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n)))

theorem continuous_closedLogAction (θ : ℝ) (u : Time) (f : ClosedLogRow n →ᵇ ℝ) :
    Continuous (closedLogAction θ u f) := by
  let F : Path (ClosedLogRow n) →ᵇ ℝ := f.compContinuous ⟨fun p => p u, continuous_eval_const u⟩
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp (continuous_closedLogStatePathLaw θ n)

theorem closedLogAction_bound (θ : ℝ) (u : Time) (f : ClosedLogRow n →ᵇ ℝ) (a : ClosedLogRow n) :
    ‖closedLogAction θ u f a‖ ≤ ‖f‖ := by
  exact (norm_integral_le_of_norm_le_const
    (μ := (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))))
    (ae_of_all _ fun p => f.norm_coe_le_norm (p u))).trans_eq (by simp)

theorem closedLogAction_strict (θ : ℝ) (u : Time) (f : ClosedLogRow n →ᵇ ℝ) (x : StrictY n) :
    closedLogAction θ u f (strictToClosedLogRow x) =
      ∫ y : StrictY n, f (strictToClosedLogRow y) ∂glLogDoobKernel θ n u x := by
  rw [closedLogAction, closedLogStatePathLaw_eq_strict]
  change (∫ p, f (p u) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n))).map strictToClosedLogPath) = _
  have hm : Measurable (strictToClosedLogPath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hF : Measurable (fun p : Path (ClosedLogRow n) => f (p u)) :=
    f.continuous.measurable.comp (ContinuousMap.measurable_eval u)
  rw [integral_map (f := fun p : Path (ClosedLogRow n) => f (p u)) hm.aemeasurable hF.aestronglyMeasurable]
  have hf : Measurable (fun y : StrictY n => f (strictToClosedLogRow y)) :=
    f.continuous.measurable.comp (continuous_subtype_val.subtype_mk _).measurable
  rw [← strictLogPathLaw_terminal θ x u,
    integral_map (f := fun y : StrictY n => f (strictToClosedLogRow y))
      (ContinuousMap.measurable_eval u).aemeasurable hf.aestronglyMeasurable]
  rfl

def closedLogActionBCF (θ : ℝ) (u : Time) (f : ClosedLogRow n →ᵇ ℝ) : ClosedLogRow n →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨closedLogAction θ u f, continuous_closedLogAction θ u f⟩ (2*‖f‖)
    (fun a b => (dist_le_norm_add_norm _ _).trans (add_le_add (closedLogAction_bound θ u f a) (closedLogAction_bound θ u f b)) |>.trans_eq (by ring))

theorem strictLogPathLaw_weighted_test (θ : ℝ) (x : StrictY n) (s u : Time)
    (f : StrictY n →ᵇ ℝ) (H : Path (StrictY n) → ℝ)
    (hH : StronglyMeasurable[pathFiltration s] H) (C : ℝ) (hC : ∀ p, ‖H p‖ ≤ C) :
    (∫ p, H p * f (p (s+u)) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n)))) =
      ∫ p, H p * (∫ y, f y ∂glLogDoobKernel θ n u (p s)) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n))) := by
  let P : Measure (Path (StrictY n)) := strictLogPathLaw θ x
  have hi : Integrable (fun p : Path (StrictY n) => f (p (s+u))) P :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  have hprod : Integrable (H * fun p : Path (StrictY n) => f (p (s+u))) P :=
    hi.bdd_mul (hH.mono (pathFiltration.le s)).aestronglyMeasurable (ae_of_all _ hC)
  have hmarkov := strictLogPathLaw_isMarkov θ x s u f f.continuous.measurable
    ⟨‖f‖, fun y => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y⟩
  have h := (condExp_mul_of_stronglyMeasurable_left hH hprod hi).trans
    (hmarkov.mono fun p hp => congrArg (H p * ·) hp)
  exact (integral_condExp (pathFiltration.le s)).symm.trans (integral_congr_ae h)

theorem closedLogStatePathLaw_strict_test (θ : ℝ) (x : StrictY n) (s u : Time)
    (f : ClosedLogRow n →ᵇ ℝ) (g : C(Iic s, ClosedLogRow n) →ᵇ ℝ) :
    (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(closedLogStatePathLaw θ (strictToClosedLogRow x) : Measure (Path (ClosedLogRow n)))) =
      ∫ p, g (pathPrefix s p) * closedLogAction θ u f (p s)
        ∂(closedLogStatePathLaw θ (strictToClosedLogRow x) : Measure (Path (ClosedLogRow n))) := by
  let J := strictToClosedLogPath (n := n)
  have hJc : Continuous J := ContinuousMap.continuous_postcomp _
  let f' : StrictY n →ᵇ ℝ := f.compContinuous ⟨strictToClosedLogRow, continuous_subtype_val.subtype_mk _⟩
  let H (p : Path (StrictY n)) := g (pathPrefix s (J p))
  have hG : StronglyMeasurable[pathFiltration (S := ClosedLogRow n) s]
      (fun p : Path (ClosedLogRow n) => g (pathPrefix s p)) := by
    apply Measurable.stronglyMeasurable
    rw [pathFiltration_eq_comap_pathPrefix]
    exact g.continuous.measurable.comp (comap_measurable _)
  have hFil : (pathFiltration (S := ClosedLogRow n) s).comap J ≤ pathFiltration (S := StrictY n) s :=
    pathFiltration_comap_le pathFiltration J (fun r =>
      (continuous_subtype_val.subtype_mk _).measurable.comp (pathFiltration_measurable_eval r r le_rfl)) s
  have hH : StronglyMeasurable[pathFiltration s] H := hG.comp_measurable (Measurable.of_comap_le hFil)
  have h := strictLogPathLaw_weighted_test θ x s u f' H hH ‖g‖ (fun p => g.norm_coe_le_norm _)
  rw [closedLogStatePathLaw_eq_strict]
  change (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n))).map J) =
    ∫ p, g (pathPrefix s p) * closedLogAction θ u f (p s) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n))).map J
  have hL : Measurable (fun p : Path (ClosedLogRow n) => g (pathPrefix s p) * f (p (s+u))) :=
    (g.continuous.measurable.comp (continuous_pathPrefix s).measurable).mul
      (f.continuous.measurable.comp (ContinuousMap.measurable_eval _))
  have hR : Measurable (fun p : Path (ClosedLogRow n) => g (pathPrefix s p) * closedLogAction θ u f (p s)) :=
    (g.continuous.measurable.comp (continuous_pathPrefix s).measurable).mul
      ((continuous_closedLogAction θ u f).measurable.comp (ContinuousMap.measurable_eval _))
  rw [integral_map hJc.measurable.aemeasurable hL.aestronglyMeasurable,
    integral_map hJc.measurable.aemeasurable hR.aestronglyMeasurable]
  change (∫ p, H p * f' (p (s+u)) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n)))) =
    ∫ p, H p * closedLogAction θ u f (strictToClosedLogRow (p s)) ∂(strictLogPathLaw θ x : Measure (Path (StrictY n)))
  simp_rw [closedLogAction_strict]
  exact h

/-- The exact deterministic-time Markov identity on all bounded continuous
past-prefix tests, now including tied initial rows. -/
theorem closedLogStatePathLaw_markov_test (θ : ℝ) (a : ClosedLogRow n) (s u : Time)
    (f : ClosedLogRow n →ᵇ ℝ) (g : C(Iic s, ClosedLogRow n) →ᵇ ℝ) :
    (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n)))) =
      ∫ p, g (pathPrefix s p) * closedLogAction θ u f (p s)
        ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))) := by
  let G : Path (ClosedLogRow n) →ᵇ ℝ := g.compContinuous ⟨pathPrefix s, continuous_pathPrefix s⟩
  let F : Path (ClosedLogRow n) →ᵇ ℝ := f.compContinuous ⟨fun p => p (s+u), continuous_eval_const _⟩
  let R : Path (ClosedLogRow n) →ᵇ ℝ := (closedLogActionBCF θ u f).compContinuous ⟨fun p => p s, continuous_eval_const _⟩
  have hseq : Tendsto (fun k => strictToClosedLogRow (strictLogRowApprox a.val a.property k)) atTop (𝓝 a) :=
    tendsto_subtype_rng.mpr (strictLogRowApprox_tendsto a.val a.property)
  have hL := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G*F)).comp
    (continuous_closedLogStatePathLaw θ n)).continuousAt.tendsto.comp hseq
  have hR := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G*R)).comp
    (continuous_closedLogStatePathLaw θ n)).continuousAt.tendsto.comp hseq
  have he : (fun k => ∫ p, (G*F) p ∂(closedLogStatePathLaw θ
      (strictToClosedLogRow (strictLogRowApprox a.val a.property k)) : Measure (Path (ClosedLogRow n)))) =
      fun k => ∫ p, (G*R) p ∂(closedLogStatePathLaw θ
        (strictToClosedLogRow (strictLogRowApprox a.val a.property k)) : Measure (Path (ClosedLogRow n))) :=
    funext fun k => closedLogStatePathLaw_strict_test θ (strictLogRowApprox a.val a.property k) s u f g
  change Tendsto (fun k => ∫ p, (G*F) p ∂(closedLogStatePathLaw θ
    (strictToClosedLogRow (strictLogRowApprox a.val a.property k)) : Measure (Path (ClosedLogRow n)))) atTop _ at hL
  rw [he] at hL
  exact tendsto_nhds_unique hL hR

/-- Deterministic-time conditional Markov identity for every bounded
continuous terminal observable, on the literal canonical past, including
tied starts. -/
theorem closedLogStatePathLaw_markov_continuous (θ : ℝ) (a : ClosedLogRow n) (s u : Time)
    (f : ClosedLogRow n →ᵇ ℝ) :
    condExp (pathFiltration s) (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n)))
      (fun p => f (p (s+u))) =ᵐ[(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n)))]
        fun p => closedLogAction θ u f (p s) := by
  let P : Measure (Path (ClosedLogRow n)) := closedLogStatePathLaw θ a
  let Y (p : Path (ClosedLogRow n)) := closedLogAction θ u f (p s)
  let Z (p : Path (ClosedLogRow n)) := f (p (s+u))
  have hYa : StronglyMeasurable[pathFiltration s] Y :=
    (continuous_closedLogAction θ u f).measurable.stronglyMeasurable.comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hYm : Measurable Y := (hYa.mono (pathFiltration.le s)).measurable
  have hZm : Measurable Z := f.continuous.measurable.comp (ContinuousMap.measurable_eval _)
  have hYi : Integrable Y P := (integrable_const ‖f‖).mono' hYm.aestronglyMeasurable
    (ae_of_all _ fun p => closedLogAction_bound θ u f (p s))
  have hZi : Integrable Z P := (integrable_const ‖f‖).mono' hZm.aestronglyMeasurable
    (ae_of_all _ fun p => f.norm_coe_le_norm _)
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hZi
    (fun _ _ _ => hYi.integrableOn) _ hYa.aestronglyMeasurable).symm
  intro A hA _
  rw [pathFiltration_eq_comap_pathPrefix] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact setIntegral_eq_of_continuous_tests (continuous_pathPrefix s).measurable hYm hZm ‖f‖
    (fun p => ⟨closedLogAction_bound θ u f (p s), f.norm_coe_le_norm _⟩)
    (fun g => (closedLogStatePathLaw_markov_test θ a s u f g).symm) B hB

end GLNSpde
