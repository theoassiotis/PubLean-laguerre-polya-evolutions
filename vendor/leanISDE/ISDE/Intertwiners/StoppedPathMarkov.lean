import ISDE.Intertwiners.ContinuousPathMarkov
import ISDE.Intertwiners.FellerNormContinuity
import LaguerreEvolution.Internal.CountableMartingaleMaximal
import Mathlib.Probability.Martingale.Basic

/-! Markov tests after a finite stopping time. The deterministic-horizon
prediction is a bounded martingale in the shifted stopped filtration. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace WithTop
open scoped ENNReal NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

variable {τ : Path E → Time}

theorem pathStoppingTime_add (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (u : Time) : IsStoppingTime pathFiltration (fun p => (↑(τ p + u) : WithTop Time)) := by
  intro t
  by_cases hu : u ≤ t
  · have he : {p : Path E | (↑(τ p + u) : WithTop Time) ≤ t} =
        {p | (τ p : WithTop Time) ≤ (t-u : Time)} := by
      ext p
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      constructor
      · intro h
        simpa using tsub_le_tsub_right h u
      · intro h
        have h' : τ p + u ≤ (t-u)+u := by gcongr
        rwa [tsub_add_cancel_of_le hu] at h'
    rw [he]
    exact pathFiltration.mono tsub_le_self _ (hτ.measurableSet_le (t-u))
  · have he : {p : Path E | (↑(τ p + u) : WithTop Time) ≤ t} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_empty_iff_false, iff_false]
      exact fun h => hu (le_add_self.trans h)
    rw [he]
    exact @MeasurableSet.empty _ (pathFiltration t)

theorem measurable_stopped_pathEvaluation
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    Measurable[hτ.measurableSpace, inferInstance] (fun p => p (τ p)) := by
  let X (s : Time) (p : Path E) := p s
  have hX : StronglyAdapted pathFiltration X :=
    Filtration.stronglyAdapted_natural (u := X) (fun s => (ContinuousMap.measurable_eval s).stronglyMeasurable)
  have hXc (p : Path E) : Continuous (fun s => X s p) := p.continuous
  exact measurable_stoppedValue (hX.isStronglyProgressive_of_continuous hXc) hτ

variable {P : MarkovSemigroup E} {μ : ProbabilityMeasure (Path E)}

private theorem norm_feller_eval_le (F : IsFeller P) (u : Time) (f : C₀(E, ℝ)) (x : E) :
    ‖F.operator u f x‖ ≤ ‖f‖ :=
  ((F.operator u f).toBCF.norm_coe_le_norm x).trans (F.norm_operator_apply_le u f)

/-- Conditional form of the strong Markov law for a C₀ test with norm at most one. -/
theorem StrongMarkovLaw.condExp_stopped (h : StrongMarkovLaw P μ) (F : IsFeller P)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (t : Time) (f : C₀(E, ℝ)) (hf : ‖f‖ ≤ 1) :
    μ.toMeasure[(fun p => f (p (τ p+t))) | hτ.measurableSpace] =ᵐ[μ.toMeasure]
      fun p => F.operator t f (p (τ p)) := by
  have hm := measurable_stopped_pathEvaluation hτ
  have hτm : Measurable τ := WithTop.measurable_untopA.comp hτ.measurable'
  have hm' (u : Time) : Measurable (fun p : Path E => p (τ p+u)) :=
    (continuous_eval : Continuous (fun q : Path E × Time => q.1 q.2)).measurable.comp
      (measurable_id.prodMk (hτm.add_const u))
  have hi : Integrable (fun p : Path E => f (p (τ p+t))) μ.toMeasure :=
    Integrable.of_bound (f.continuous.measurable.comp (hm' t)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p => f.toBCF.norm_coe_le_norm _)
  have hg : StronglyMeasurable[hτ.measurableSpace] (fun p : Path E => F.operator t f (p (τ p))) :=
    ((F.operator t f).continuous.measurable.comp hm).stronglyMeasurable
  have hj : Integrable (fun p : Path E => F.operator t f (p (τ p))) μ.toMeasure :=
    Integrable.of_bound ((F.operator t f).continuous.measurable.comp
      (by simpa only [add_zero] using hm' 0)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p => norm_feller_eval_le F t f _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hi
    (fun _ _ _ => hj.integrableOn) (fun A hA _ => ?_) hg.aestronglyMeasurable
  have he := h (fun p => (τ p : WithTop Time)) hτ (Eventually.of_forall fun _ => WithTop.coe_ne_top)
    t A hA f f.continuous.measurable (fun x => (f.toBCF.norm_coe_le_norm x).trans hf)
  have hTime (v : Time) : (v : WithTop Time).untopA = v := rfl
  simpa only [F.operator_apply, hTime] using he.symm

private noncomputable def futurePathFiltration
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) (T : Time) :
    Filtration Time (inferInstance : MeasurableSpace (Path E)) where
  seq u := (pathStoppingTime_add hτ (min u T)).measurableSpace
  mono' _ _ hUV := IsStoppingTime.measurableSpace_mono _ _ fun _ => by
    apply WithTop.coe_le_coe.mpr
    gcongr
  le' u := (pathStoppingTime_add hτ (min u T)).measurableSpace_le

private noncomputable def fellerPrediction (F : IsFeller P) (τ : Path E → Time)
    (T : Time) (f : C₀(E, ℝ)) (u : Time) (p : Path E) : ℝ :=
  F.operator (T-min u T) f (p (τ p + min u T))

private theorem martingale_fellerPrediction (h : StrongMarkovLaw P μ) (F : IsFeller P)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (T : Time) (f : C₀(E, ℝ)) (hf : ‖f‖ ≤ 1) :
    Martingale (fellerPrediction F τ T f) (futurePathFiltration hτ T) (μ : Measure _) := by
  have ha : StronglyAdapted (futurePathFiltration hτ T) (fellerPrediction F τ T f) := by
    intro u
    exact ((F.operator (T-min u T) f).continuous.measurable.comp
      (measurable_stopped_pathEvaluation (pathStoppingTime_add hτ (min u T)))).stronglyMeasurable
  refine ⟨ha, fun u v huv => ?_⟩
  let a := min u T
  let b := min v T
  have hab : a ≤ b := min_le_min_right T huv
  have hbT : b ≤ T := min_le_right _ _
  have h1 : a+(b-a) = b := add_tsub_cancel_of_le hab
  let g := F.operator (T-b) f
  have hg : ‖g‖ ≤ 1 := (F.norm_operator_apply_le _ _).trans hf
  have he := h.condExp_stopped F (pathStoppingTime_add hτ a) (b-a) g hg
  simp only [add_assoc, h1] at he
  have hTime : (b-a)+(T-b) = T-a := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_sub hab, NNReal.coe_sub hbT, NNReal.coe_sub (hab.trans hbT)]
    ring
  have hOp : F.operator (b-a) g = F.operator (T-a) f := by
    change F.operator (b-a) (F.operator (T-b) f) = F.operator (T-a) f
    rw [← ContinuousLinearMap.comp_apply, ← F.operator_add, hTime]
  rw [hOp] at he
  exact he

variable [LocallyCompactSpace E]

private theorem continuous_fellerPrediction (F : IsFeller P) (τ : Path E → Time)
    (T : Time) (f : C₀(E, ℝ)) (p : Path E) :
    Continuous (fun u => fellerPrediction F τ T f u p) := by
  let c (u : Time) := min u T
  have hc : Continuous c := continuous_id.min continuous_const
  have hD : Continuous (fun u => T-c u) := by
    have h_eq (u : Time) : T-c u = ((T:ℝ)-(c u:ℝ)).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (min_le_right u T), Real.coe_toNNReal _]
      exact sub_nonneg.mpr (by exact_mod_cast min_le_right u T)
    simp_rw [h_eq]
    exact continuous_real_toNNReal.comp (continuous_const.sub (continuous_subtype_val.comp hc))
  have hIso : Isometry (fun g : C₀(E, ℝ) => g.toBCF) := by
    apply Isometry.of_dist_eq
    intro g k
    rw [dist_eq_norm, dist_eq_norm]
    exact ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g-k)
  have hFun : Continuous (fun u => (F.operator (T-c u) f).toBCF) :=
    hIso.continuous.comp ((F.continuous_operator f).comp hD)
  exact hFun.eval (p.continuous.comp (continuous_const.add hc))

/-- A weak maximal inequality for an observable after any finite stopping
time. The bound compares the stopped-window oscillation to its terminal
first moment when the semigroup changes the test by at most half the threshold. -/
theorem StrongMarkovLaw.mul_measure_stopped_oscillation_le (h : StrongMarkovLaw P μ) (F : IsFeller P)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (T : Time) (f : C₀(E, ℝ)) (hf : ‖f‖ ≤ 1) (ε : ℝ≥0)
    (hs : ∀ u ≤ T, ‖F.operator u f - f‖ ≤ (ε:ℝ)/2) :
    ((ε/2 : ℝ≥0) : ℝ≥0∞) * μ.toMeasure
      {p | ∃ u ≤ T, (ε:ℝ) < ‖f (p (τ p+u)) - f (p (τ p))‖} ≤
      ENNReal.ofReal (∫ p, ‖f (p (τ p+T)) - f (p (τ p))‖ ∂μ.toMeasure) := by
  let ℱ := futurePathFiltration hτ T
  let Y (p : Path E) := f (p (τ p))
  let M (u : Time) (p : Path E) := fellerPrediction F τ T f u p - Y p
  have hY₀ : StronglyMeasurable[ℱ 0] Y := by
    apply StronglyMeasurable.mono (f.continuous.measurable.comp
      (measurable_stopped_pathEvaluation hτ)).stronglyMeasurable
    exact hτ.measurableSpace_mono (pathStoppingTime_add hτ (min 0 T)) fun p =>
      WithTop.coe_le_coe.mpr le_self_add
  have hYi : Integrable Y μ.toMeasure := Integrable.of_bound
    (hY₀.mono (ℱ.le 0)).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun p => f.toBCF.norm_coe_le_norm _)
  have hM : Martingale M ℱ μ.toMeasure :=
    (martingale_fellerPrediction h F hτ T f hf).sub (martingale_const_fun ℱ μ.toMeasure hY₀ hYi)
  have hMT (p : Path E) : M T p = f (p (τ p+T)) - Y p := by
    simp only [M, fellerPrediction, min_self, tsub_self, F.operator_zero, ContinuousLinearMap.id_apply]
  have hNorm := LaguerreGeneral.Internal.realMartingale_norm_submartingale ℱ M hM
  have hBound (u : Time) : (∫ p, ‖M u p‖ ∂μ.toMeasure) ≤
      ∫ p, ‖f (p (τ p+T)) - Y p‖ ∂μ.toMeasure := by
    have hu' : M u = M (min u T) := by
      funext p
      simp [M, fellerPrediction, min_assoc]
    rw [hu']
    simpa only [Measure.restrict_univ, hMT] using
      hNorm.setIntegral_le (min_le_right u T) (@MeasurableSet.univ _ (ℱ (min u T)))
  have hM_cont (p : Path E) : Continuous (fun u => M u p) :=
    (continuous_fellerPrediction F τ T f p).sub continuous_const
  have hIncl : {p | ∃ u ≤ T, (ε:ℝ) < ‖f (p (τ p+u)) - f (p (τ p))‖} ⊆
      {p | ∃ n, ((ε/2 : ℝ≥0):ℝ) ≤ ‖M (denseSeq Time n) p‖} := by
    rintro p ⟨u,hu,hOsc⟩
    have he : M u p = F.operator (T-u) f (p (τ p+u)) - Y p := by
      simp [M, fellerPrediction, min_eq_left hu]
    have hClose := ((F.operator (T-u) f-f).toBCF.norm_coe_le_norm (p (τ p+u))).trans
      (hs (T-u) tsub_le_self)
    have hTriangle := norm_sub_le_norm_sub_add_norm_sub (f (p (τ p+u)))
      (F.operator (T-u) f (p (τ p+u))) (Y p)
    have hClose' : ‖f (p (τ p+u)) - F.operator (T-u) f (p (τ p+u))‖ ≤ (ε:ℝ)/2 := by
      rw [norm_sub_rev]
      exact hClose
    have hLarge : (ε:ℝ)/2 < ‖M u p‖ := by
      change (ε:ℝ) < ‖f (p (τ p+u)) - Y p‖ at hOsc
      rw [he]
      linarith
    let B := {s : Time | (ε:ℝ)/2 < ‖M s p‖}
    have hB : IsOpen B := isOpen_lt continuous_const (hM_cont p).norm
    obtain ⟨_, hs, n, rfl⟩ := (denseRange_denseSeq Time).inter_open_nonempty B hB ⟨u,hLarge⟩
    exact ⟨n, hs.le⟩
  calc
    _ ≤ ((ε/2 : ℝ≥0) : ℝ≥0∞) * μ.toMeasure
        {p | ∃ n, ((ε/2 : ℝ≥0):ℝ) ≤ ‖M (denseSeq Time n) p‖} := by
      gcongr
    _ ≤ _ := LaguerreGeneral.Internal.countable_martingale_maximal ℱ M hM _ hBound (denseSeq Time) (ε/2)

end ISDE
