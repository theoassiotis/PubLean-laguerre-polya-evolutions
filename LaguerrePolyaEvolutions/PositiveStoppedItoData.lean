module

public import LaguerrePolyaEvolutions.BoundedItoData
public import LaguerrePolyaEvolutions.PositiveEvaluationCharacteristics
public import LaguerrePolyaEvolutions.SignedTraceSquareLocalization
public import GLNSpde.Entire.PositiveTraceLimit
import Mathlib.Analysis.Normed.Module.Convex

/-! Bounded stopped finite real evaluation data on the original filtration
of the positive martingale problem, as used in (46). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open GLNSpde.Draft
open scoped BigOperators Interval Topology

namespace LaguerrePolyaEvolutions

/-- Evaluation, drift and bilinear covariance at negative real spectral arguments. -/
def positiveEvaluationValue (g : EPlus) (s : ℝ) : ℝ := (g.val.val (-s : ℂ)).re

def positiveEvaluationDriftValue (θ : ℝ) (κ : PositiveBranch) (g : EPlus) (s : ℝ) : ℝ :=
  (positiveDrift θ κ g.val.val (-s : ℂ)).re

def positiveEvaluationCovarianceValue (g : EPlus) (s u : ℝ) : ℝ :=
  (Q g.val (-s : ℂ) (-u : ℂ)).re

theorem continuous_positiveEvaluationValue (s : ℝ) : Continuous (fun g => positiveEvaluationValue g s) :=
  Complex.continuous_re.comp ((continuous_eval_const (-s : ℂ)).comp
    (continuous_subtype_val.comp continuous_subtype_val))

private theorem continuous_positiveEvaluationDriftComplex (θ : ℝ) (κ : PositiveBranch) (s : ℝ) :
    Continuous (fun g : EPlus => positiveDrift θ κ g.val.val (-s : ℂ)) := by
  simp_rw [← positiveEntireDrift_apply]
  exact (continuous_eval_const (-s : ℂ)).comp (continuous_subtype_val.comp
    ((positiveEntireDrift θ κ).continuous.comp continuous_subtype_val))

theorem continuous_positiveEvaluationDriftValue (θ : ℝ) (κ : PositiveBranch) (s : ℝ) :
    Continuous (fun g => positiveEvaluationDriftValue θ κ g s) :=
  Complex.continuous_re.comp (continuous_positiveEvaluationDriftComplex θ κ s)

private theorem continuous_positiveEvaluationCovarianceComplex (s u : ℝ) :
    Continuous (fun g : EPlus => Q g.val (-s : ℂ) (-u : ℂ)) := by
  have h : Continuous (fun g : EPlus => (g.val, (-s : ℂ), (-u : ℂ))) :=
    continuous_subtype_val.prodMk continuous_const
  exact GLNSpde.continuous_covariationDensity_entire.comp h

theorem continuous_positiveEvaluationCovarianceValue (s u : ℝ) :
    Continuous (fun g => positiveEvaluationCovarianceValue g s u) :=
  Complex.continuous_re.comp (continuous_positiveEvaluationCovarianceComplex s u)

/-- The path at the common amplitude stop. A zero exit uses the constant
mass-zero state, so the retained sample stays in the compact mass sublevel. -/
def positiveStoppedEvaluationPath {Ω : Type} (X : Ω → Path EPlus) (n : ℕ) (ω : Ω) : Path EPlus := by
  classical
  exact if 0 < positiveEvaluationExit X n ω then
    (X ω).comp ⟨fun t => min t (positiveEvaluationExit X n ω), continuous_id.min continuous_const⟩
  else ContinuousMap.const Time (GLNSpde.positiveCanonicalHomeomorph GLNSpde.positiveZeroState)

theorem positiveStoppedEvaluationPath_apply_of_pos {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (ω : Ω) (t : Time) (h : 0 < positiveEvaluationExit X n ω) :
    positiveStoppedEvaluationPath X n ω t = X ω (min t (positiveEvaluationExit X n ω)) := by
  simp only [positiveStoppedEvaluationPath, ite_eq_left h, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]

theorem positiveStoppedEvaluationPath_apply_of_not_pos {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (ω : Ω) (t : Time) (h : ¬ 0 < positiveEvaluationExit X n ω) :
    positiveStoppedEvaluationPath X n ω t =
      GLNSpde.positiveCanonicalHomeomorph GLNSpde.positiveZeroState := by
  simp only [positiveStoppedEvaluationPath, ite_eq_right h, ContinuousMap.const_apply]

private theorem positiveEvaluationExit_le_cap {Ω : Type} (X : Ω → Path EPlus) (n : ℕ) (ω : Ω) :
    positiveEvaluationExit X n ω ≤ (n : Time) := GLNSpde.amplitudeExit_le _ n

theorem positiveStoppedEvaluationPath_mem_sublevel {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (ω : Ω) (t : Time) : positiveGamma (positiveStoppedEvaluationPath X n ω t) ≤ n := by
  by_cases h : 0 < positiveEvaluationExit X n ω
  · rw [positiveStoppedEvaluationPath_apply_of_pos X n ω t h]
    exact (le_abs_self _).trans (GLNSpde.amplitudeExit_through
      ⟨fun r => positiveGamma (X ω r), continuous_positiveGamma.comp (X ω).continuous⟩ n h
      (min_le_right _ _))
  · rw [positiveStoppedEvaluationPath_apply_of_not_pos X n ω t h]
    simp [positiveGamma, positiveCoordinates, GLNSpde.positiveZeroState]

theorem positiveEvaluationExit_eq_zero_of_initialMass_gt {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (ω : Ω) (h : (n : ℝ) < positiveGamma (X ω 0)) : positiveEvaluationExit X n ω = 0 := by
  apply eq_zero_of_nonpos
  by_contra! hp
  have hb := positiveStoppedEvaluationPath_mem_sublevel X n ω 0
  rw [positiveStoppedEvaluationPath_apply_of_pos X n ω 0 hp,
    min_eq_left (show (0 : Time) ≤ positiveEvaluationExit X n ω from bot_le)] at hb
  exact h.not_ge hb

/-- A real state observation as a time density up to the cutoff, with zero
density at every time on paths whose cutoff is zero. -/
def positiveStoppedDensity {Ω : Type} (X : Ω → Path EPlus) (n : ℕ) (G : EPlus → ℝ) : Process Ω ℝ := by
  classical
  exact fun t ω => if 0 < positiveEvaluationExit X n ω then
    traceCutoffDensity (fun r p => G (X p r)) (positiveEvaluationExit X n) t ω else 0

theorem positiveStoppedDensity_apply {Ω : Type} (X : Ω → Path EPlus) (n : ℕ) (G : EPlus → ℝ)
    (t : Time) (ω : Ω) : positiveStoppedDensity X n G t ω =
      if 0 < positiveEvaluationExit X n ω ∧ t ≤ positiveEvaluationExit X n ω then G (X ω t) else 0 := by
  classical
  by_cases hp : 0 < positiveEvaluationExit X n ω <;> simp [positiveStoppedDensity, traceCutoffDensity, hp]

theorem positiveStoppedDensity_eq_zero_after {Ω : Type} (X : Ω → Path EPlus) (n : ℕ) (G : EPlus → ℝ)
    (t : Time) (ω : Ω) (h : positiveEvaluationExit X n ω < t) : positiveStoppedDensity X n G t ω = 0 := by
  rw [positiveStoppedDensity_apply, ite_eq_right (fun ht => h.not_ge ht.2)]

theorem positiveStoppedDensity_continuousOn_cutoff {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    {G : EPlus → ℝ} (hG : Continuous G) (ω : Ω) :
    ContinuousOn (fun t => positiveStoppedDensity X n G t ω) (Icc 0 (positiveEvaluationExit X n ω)) := by
  by_cases h : 0 < positiveEvaluationExit X n ω
  · apply (hG.comp (X ω).continuous).continuousOn.congr
    intro t ht
    change positiveStoppedDensity X n G t ω = G (X ω t)
    rw [positiveStoppedDensity_apply, ite_eq_left ⟨h, ht.2⟩]
  · apply (continuous_const (y := (0 : ℝ))).continuousOn.congr
    intro t _
    simp [positiveStoppedDensity_apply, h]

private theorem positiveEvaluationExit_pos_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n : ℕ) : MeasurableSet[F 0] {ω | 0 < positiveEvaluationExit X n ω} := by
  simpa only [WithTop.coe_lt_coe] using (isStoppingTime_positiveEvaluationExit hX n).measurableSet_gt 0

private theorem positiveObservation_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {G : EPlus → Y} (hG : Continuous G) : StronglyAdapted F (fun t ω => G (X ω t)) := by
  intro t
  have ha : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := EPlus)]
    exact hX.2.2.1 t
  exact (hG.measurable.comp ha).stronglyMeasurable

theorem positiveStoppedDensity_progressive {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n : ℕ) {G : EPlus → ℝ} (hG : Continuous G) : IsStronglyProgressive F (positiveStoppedDensity X n G) := by
  classical
  have hρ := isStoppingTime_positiveEvaluationExit hX n
  have hbase := (positiveObservation_stronglyAdapted hX hG).isStronglyProgressive_of_continuous
    (fun ω => hG.comp (X ω).continuous)
  have hcut := traceCutoffDensity_progressive hbase (positiveEvaluationExit X n) hρ
  intro T
  have hA : MeasurableSet[F T] {ω : Ω | 0 < positiveEvaluationExit X n ω} :=
    F.mono bot_le _ (positiveEvaluationExit_pos_measurable hX n)
  let : MeasurableSpace Ω := F T
  exact (Measurable.ite (hA.preimage (measurable_snd : Measurable (Prod.snd : Iic T × Ω → Ω)))
    (hcut T).measurable measurable_const).stronglyMeasurable

theorem primitive_positiveStoppedDensity_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n : ℕ) {G : EPlus → ℝ} (hG : Continuous G) :
    StronglyAdapted F (primitive (positiveStoppedDensity X n G)) :=
  stronglyAdapted_timeIntegral_of_progressive (positiveStoppedDensity_progressive hX n hG)

theorem primitive_positiveStoppedDensity {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (G : EPlus → ℝ) (t : Time) (ω : Ω) :
    primitive (positiveStoppedDensity X n G) t ω =
      if 0 < positiveEvaluationExit X n ω then
        timeIntegral (fun r => G (X ω r)) (min t (positiveEvaluationExit X n ω)) else 0 := by
  classical
  by_cases h : 0 < positiveEvaluationExit X n ω
  · simp only [primitive, positiveStoppedDensity, ite_eq_left h]
    exact timeIntegral_traceCutoffDensity (fun r p => G (X p r)) (positiveEvaluationExit X n) t ω
  · simp [primitive, positiveStoppedDensity, h, timeIntegral]

private theorem stoppedProcess_finite_apply {Ω A : Type} (Y : Process Ω A) (ρ : Ω → Time)
    (t : Time) (ω : Ω) : stoppedProcess Y (fun p => (ρ p : WithTop Time)) t ω =
      Y (min t (ρ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

private theorem positiveEvaluationResidual_eq_realPrimitive {Ω : Type} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (s : ℝ) (t : Time) (ω : Ω) :
    positiveEvaluationResidual θ κ X s t ω = positiveEvaluationValue (X ω t) s -
      positiveEvaluationValue (X ω 0) s - timeIntegral (fun r => positiveEvaluationDriftValue θ κ (X ω r) s) t := by
  have hc := (continuous_positiveEvaluationDriftComplex θ κ s).comp
    ((X ω).continuous.comp continuous_real_toNNReal)
  simp only [positiveEvaluationResidual, residual, Complex.sub_re, positiveEvaluationValue]
  congr 1
  exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 (t : ℝ))).symm

private theorem positiveEvaluationBracket_eq_realPrimitive {Ω : Type} (X : Ω → Path EPlus)
    (s u : ℝ) (t : Time) (ω : Ω) : positiveEvaluationBracket X s u t ω =
      timeIntegral (fun r => positiveEvaluationCovarianceValue (X ω r) s u) t := by
  have hc := (continuous_positiveEvaluationCovarianceComplex s u).comp
    ((X ω).continuous.comp continuous_real_toNNReal)
  exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 (t : ℝ))).symm

/-- The bounded evaluation vector on the stopped path. -/
def positiveStoppedEvaluation {Ω : Type} {k : ℕ} (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) :
    Process Ω (Fin k → ℝ) := fun t ω i => positiveEvaluationValue (positiveStoppedEvaluationPath X n ω t) (s i)

theorem positiveStoppedEvaluation_apply_of_pos {Ω : Type} {k : ℕ}
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (t : Time) (ω : Ω)
    (h : 0 < positiveEvaluationExit X n ω) : positiveStoppedEvaluation X n s t ω =
      fun i => positiveEvaluationValue (X ω (min t (positiveEvaluationExit X n ω))) (s i) := by
  funext i
  simp only [positiveStoppedEvaluation, positiveStoppedEvaluationPath_apply_of_pos X n ω t h]

theorem positiveStoppedEvaluation_apply_of_not_pos {Ω : Type} {k : ℕ}
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (t : Time) (ω : Ω)
    (h : ¬ 0 < positiveEvaluationExit X n ω) : positiveStoppedEvaluation X n s t ω =
      fun i => positiveEvaluationValue (GLNSpde.positiveCanonicalHomeomorph GLNSpde.positiveZeroState) (s i) := by
  funext i
  simp only [positiveStoppedEvaluation, positiveStoppedEvaluationPath_apply_of_not_pos X n ω t h]

def positiveStoppedDrift {Ω : Type} {k : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (i : Fin k) : Process Ω ℝ :=
  positiveStoppedDensity X n (fun g => positiveEvaluationDriftValue θ κ g (s i))

def positiveStoppedCovariance {Ω : Type} {k : ℕ} (X : Ω → Path EPlus) (n : ℕ)
    (s : Fin k → ℝ) (i j : Fin k) : Process Ω ℝ :=
  positiveStoppedDensity X n (fun g => positiveEvaluationCovarianceValue g (s i) (s j))

theorem positiveStoppedEvaluation_coordinateResidual {Ω : Type} {k : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (i : Fin k) :
    coordinateResidual (positiveStoppedEvaluation X n s) (positiveStoppedDrift θ κ X n s) i =
      stoppedProcess (positiveEvaluationResidual θ κ X (s i)) (fun ω => (positiveEvaluationExit X n ω : WithTop Time)) := by
  classical
  funext t ω
  rw [stoppedProcess_finite_apply, positiveEvaluationResidual_eq_realPrimitive]
  by_cases h : 0 < positiveEvaluationExit X n ω
  · simp only [coordinateResidual, positiveStoppedEvaluation, positiveStoppedDrift,
      primitive_positiveStoppedDensity, ite_eq_left h, positiveStoppedEvaluationPath_apply_of_pos X n ω _ h]
    rw [min_eq_left (show (0 : Time) ≤ positiveEvaluationExit X n ω from bot_le)]
  · have h0 : positiveEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [coordinateResidual, positiveStoppedEvaluation, positiveStoppedDrift, primitive_positiveStoppedDensity,
      positiveStoppedEvaluationPath_apply_of_not_pos X n ω _ h, h0, timeIntegral]

theorem positiveStoppedCovariance_primitive {Ω : Type} {k : ℕ} (X : Ω → Path EPlus) (n : ℕ)
    (s : Fin k → ℝ) (i j : Fin k) : primitive (positiveStoppedCovariance X n s i j) =
      stoppedProcess (positiveEvaluationBracket X (s i) (s j)) (fun ω => (positiveEvaluationExit X n ω : WithTop Time)) := by
  classical
  funext t ω
  rw [positiveStoppedCovariance, primitive_positiveStoppedDensity, stoppedProcess_finite_apply,
    positiveEvaluationBracket_eq_realPrimitive]
  by_cases h : 0 < positiveEvaluationExit X n ω
  · simp only [ite_eq_left h]
  · have h0 : positiveEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [h0, timeIntegral]

private theorem positiveStoppedEvaluation_continuous {Ω : Type} {k : ℕ}
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (ω : Ω) :
    Continuous (fun t => positiveStoppedEvaluation X n s t ω) :=
  (continuous_pi (fun i => continuous_positiveEvaluationValue (s i))).comp
    (positiveStoppedEvaluationPath X n ω).continuous

private theorem positiveStoppedEvaluation_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n k : ℕ) (s : Fin k → ℝ) : StronglyAdapted F (positiveStoppedEvaluation X n s) := by
  classical
  let H (g : EPlus) (i : Fin k) : ℝ := positiveEvaluationValue g (s i)
  have hH : Continuous H := continuous_pi (fun i => continuous_positiveEvaluationValue (s i))
  have hstop := (positiveObservation_stronglyAdapted hX hH).stoppedProcess
    (fun ω => hH.comp (X ω).continuous) (isStoppingTime_positiveEvaluationExit hX n)
  intro t
  have he : positiveStoppedEvaluation X n s t = fun ω => if 0 < positiveEvaluationExit X n ω then
      stoppedProcess (fun r p => H (X p r)) (fun p => (positiveEvaluationExit X n p : WithTop Time)) t ω
      else H (GLNSpde.positiveCanonicalHomeomorph GLNSpde.positiveZeroState) := by
    funext ω
    by_cases h : 0 < positiveEvaluationExit X n ω
    · simp only [ite_eq_left h, stoppedProcess_finite_apply,
        positiveStoppedEvaluation_apply_of_pos X n s t ω h, H]
    · simp only [ite_eq_right h, positiveStoppedEvaluation_apply_of_not_pos X n s t ω h, H]
  rw [he]
  have hAt : MeasurableSet[F t] {ω : Ω | 0 < positiveEvaluationExit X n ω} :=
    F.mono bot_le _ (positiveEvaluationExit_pos_measurable hX n)
  let : MeasurableSpace Ω := F t
  exact (Measurable.ite hAt (hstop t).measurable measurable_const).stronglyMeasurable

theorem one_le_positiveStoppedEvaluation {Ω : Type} {k : ℕ} (X : Ω → Path EPlus)
    (n : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i) (t : Time) (ω : Ω) (i : Fin k) :
    1 ≤ positiveStoppedEvaluation X n s t ω i :=
  positive_eval_neg_re_ge_one _ (s i) (hs i)

private theorem positiveStoppedDensity_bounded {Ω I : Type} [Fintype I]
    (X : Ω → Path EPlus) (n : ℕ) (G : I → EPlus → ℝ) (hG : ∀ i, Continuous (G i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t ω, ‖positiveStoppedDensity X n (G i) t ω‖ ≤ C := by
  have hC : Continuous (fun g => fun i => G i g) := continuous_pi hG
  obtain ⟨B, hB⟩ := (isCompact_positiveGammaSublevel n).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun i t ω => ?_⟩
  rw [positiveStoppedDensity_apply]
  split_ifs with h
  · have hb := positiveStoppedEvaluationPath_mem_sublevel X n ω t
    rw [positiveStoppedEvaluationPath_apply_of_pos X n ω t h.1, min_eq_left h.2] at hb
    exact (norm_le_pi_norm (fun j => G j (X ω t)) i).trans
      ((hB _ hb).trans (le_max_left _ _))
  · simpa only [norm_zero] using le_max_right B 0

private theorem norm_primitive_positiveStoppedDensity_le {Ω : Type} (X : Ω → Path EPlus)
    (n : ℕ) (G : EPlus → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ t ω, ‖positiveStoppedDensity X n G t ω‖ ≤ C) (t : Time) (ω : Ω) :
    ‖primitive (positiveStoppedDensity X n G) t ω‖ ≤ C * n := by
  let r := min t (positiveEvaluationExit X n ω)
  have he : primitive (positiveStoppedDensity X n G) t ω =
      primitive (positiveStoppedDensity X n G) r ω := by
    simp only [primitive_positiveStoppedDensity, r, min_assoc, min_self]
  calc
    _ = ‖primitive (positiveStoppedDensity X n G) r ω‖ := congrArg norm he
    _ ≤ C * |(r : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hB x.toNNReal ω)
    _ = C * (r : ℝ) := by rw [sub_zero, abs_of_nonneg r.coe_nonneg]
    _ ≤ C * n := by
      apply mul_le_mul_of_nonneg_left ?_ hC
      exact_mod_cast (min_le_right t (positiveEvaluationExit X n ω)).trans (positiveEvaluationExit_le_cap X n ω)

/-- The finite stopped observations give bounded Itô data on the original
filtration, with the same stopping time in every covariance coordinate. -/
theorem positiveStoppedEvaluation_boundedItoData {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n : ℕ) {k : ℕ} (s : Fin k → ℝ) :
    ∃ K : Set (Fin k → ℝ), IsCompact K ∧ Convex ℝ K ∧
      BoundedItoData (P : Measure Ω) F (positiveStoppedEvaluation X n s)
        (positiveStoppedDrift θ κ X n s) (positiveStoppedCovariance X n s) K := by
  let H (g : EPlus) (i : Fin k) := positiveEvaluationValue g (s i)
  have hH : Continuous H := continuous_pi (fun i => continuous_positiveEvaluationValue (s i))
  obtain ⟨C, hC⟩ := (isCompact_positiveGammaSublevel n).exists_bound_of_continuousOn hH.continuousOn
  let B := max C 0
  have hstate (t : Time) (ω : Ω) : ‖positiveStoppedEvaluation X n s t ω‖ ≤ B :=
    (hC _ (positiveStoppedEvaluationPath_mem_sublevel X n ω t)).trans (le_max_left _ _)
  let d (i : Fin k) (g : EPlus) := positiveEvaluationDriftValue θ κ g (s i)
  let c (p : Fin k × Fin k) (g : EPlus) := positiveEvaluationCovarianceValue g (s p.1) (s p.2)
  obtain ⟨D, hD, hd⟩ := positiveStoppedDensity_bounded X n d
    (fun i => continuous_positiveEvaluationDriftValue θ κ (s i))
  obtain ⟨Cq, hCq, hc⟩ := positiveStoppedDensity_bounded X n c
    (fun p => continuous_positiveEvaluationCovarianceValue (s p.1) (s p.2))
  have hcoord (i : Fin k) (t : Time) (ω : Ω) : ‖positiveStoppedEvaluation X n s t ω i‖ ≤ B :=
    (norm_le_pi_norm _ i).trans (hstate t ω)
  refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  refine ⟨positiveStoppedEvaluation_stronglyAdapted hX n k s,
    positiveStoppedEvaluation_continuous X n s,
    (fun t ω => by simpa only [Metric.mem_closedBall, dist_zero_right] using hstate t ω),
    (fun i => positiveStoppedDensity_progressive hX n (continuous_positiveEvaluationDriftValue θ κ (s i))),
    (fun i j => positiveStoppedDensity_progressive hX n (continuous_positiveEvaluationCovarianceValue (s i) (s j))),
    ⟨D, hd⟩, ⟨Cq, fun i j => hc (i, j)⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨B + B + D * n, fun i t ω => ?_⟩
    unfold coordinateResidual
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hcoord i t ω) (hcoord i 0 ω)))
      (norm_primitive_positiveStoppedDensity_le X n (d i) hD (hd i) t ω))
  · exact ⟨Cq * n, fun i j t ω => norm_primitive_positiveStoppedDensity_le X n (c (i, j))
      hCq (hc (i, j)) t ω⟩
  · intro i
    rw [positiveStoppedEvaluation_coordinateResidual]
    exact positiveEvaluationResidual_stoppedMartingale hX (s i) n
  · intro i j
    simp_rw [positiveStoppedEvaluation_coordinateResidual, positiveStoppedCovariance_primitive]
    exact positiveEvaluationBracket_stoppedCompensatedMartingale hX (s i) (s j) n

/-- The finite-vector Taylor contraction against the unstopped positive
evaluation characteristics. -/
def positiveEvaluationItoGeneratorValue {k : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (s : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (g : EPlus) : ℝ :=
  itoGenerator f (fun i => positiveEvaluationValue g (s i))
    (fun i => positiveEvaluationDriftValue θ κ g (s i))
    (fun i j => positiveEvaluationCovarianceValue g (s i) (s j))

theorem positiveStoppedItoGenerator_eq_density {Ω : Type} {k : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (t : Time) (ω : Ω) :
    itoGenerator f (positiveStoppedEvaluation X n s t ω)
      (fun i => positiveStoppedDrift θ κ X n s i t ω)
      (fun i j => positiveStoppedCovariance X n s i j t ω) =
        positiveStoppedDensity X n (positiveEvaluationItoGeneratorValue θ κ s f) t ω := by
  classical
  by_cases h : 0 < positiveEvaluationExit X n ω ∧ t ≤ positiveEvaluationExit X n ω
  · simp only [positiveStoppedDrift, positiveStoppedCovariance, positiveStoppedDensity_apply,
      ite_eq_left h, positiveStoppedEvaluation_apply_of_pos X n s t ω h.1,
      min_eq_left h.2, positiveEvaluationItoGeneratorValue]
  · simp only [positiveStoppedDrift, positiveStoppedCovariance, positiveStoppedDensity_apply,
      ite_eq_right h, itoGenerator, mul_zero, Finset.sum_const_zero, add_zero]

/-- The residual made from the bounded data is the original functional
residual stopped at the common finite exit. This includes the zero-exit paths. -/
theorem positiveStoppedEvaluation_functionalResidual {Ω : Type} {k : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (n : ℕ) (s : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :
    (fun t ω => f (positiveStoppedEvaluation X n s t ω) - f (positiveStoppedEvaluation X n s 0 ω) -
      timeIntegral (fun r => itoGenerator f (positiveStoppedEvaluation X n s r ω)
        (fun i => positiveStoppedDrift θ κ X n s i r ω)
        (fun i j => positiveStoppedCovariance X n s i j r ω)) t) =
    stoppedProcess (fun t ω => f (fun i => positiveEvaluationValue (X ω t) (s i)) -
      f (fun i => positiveEvaluationValue (X ω 0) (s i)) -
        timeIntegral (fun r => positiveEvaluationItoGeneratorValue θ κ s f (X ω r)) t)
      (fun ω => (positiveEvaluationExit X n ω : WithTop Time)) := by
  classical
  funext t ω
  simp_rw [positiveStoppedItoGenerator_eq_density, stoppedProcess_finite_apply]
  change f (positiveStoppedEvaluation X n s t ω) - f (positiveStoppedEvaluation X n s 0 ω) -
    primitive (positiveStoppedDensity X n (positiveEvaluationItoGeneratorValue θ κ s f)) t ω = _
  rw [primitive_positiveStoppedDensity]
  by_cases h : 0 < positiveEvaluationExit X n ω
  · simp only [ite_eq_left h, positiveStoppedEvaluation_apply_of_pos X n s t ω h,
      positiveStoppedEvaluation_apply_of_pos X n s 0 ω h]
    rw [min_eq_left (show (0 : Time) ≤ positiveEvaluationExit X n ω from bot_le)]
  · have h0 : positiveEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [positiveStoppedEvaluation_apply_of_not_pos X n s t ω h,
      positiveStoppedEvaluation_apply_of_not_pos X n s 0 ω h, h0, timeIntegral]

end LaguerrePolyaEvolutions
