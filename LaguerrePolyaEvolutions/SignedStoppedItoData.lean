module

public import LaguerrePolyaEvolutions.BoundedItoData
public import LaguerrePolyaEvolutions.SignedEvaluationCharacteristics
public import LaguerrePolyaEvolutions.SignedTraceSquareMartingale
import Mathlib.Analysis.Normed.Module.Convex

/-! Bounded stopped real data for a finite family of signed evaluation points
on the original filtration of the complex martingale problem. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Interval Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

private def zeroSignedParameters : Upsilon :=
  ⟨(0, 0, 0, 0), by
    simp [signedState, orderedNonnegative, sumSquares]
    exact antitone_const⟩

/-- The canonical signed entire function identically equal to one. -/
@[no_expose] def signedOneState : E := signedCanonicalHomeomorph zeroSignedParameters

@[simp] theorem signedOneState_eval (z : ℂ) : signedOneState.1.1 z = 1 := by
  rw [signedOneState, signedCanonicalHomeomorph_apply]
  simp [signedProduct, zeroSignedParameters, sumSquares, canonicalFactor]

@[simp] theorem signedSize_signedOneState : signedSize signedOneState = 0 := by
  simp [signedSize, signedGamma, signedDelta, signedCoordinates, signedOneState, zeroSignedParameters]

/-- The path stopped at the common canonical size exit. Samples with zero exit
use the constant-one path to keep every retained state in the compact sublevel. -/
def signedStoppedEvaluationPath {Ω : Type} (X : Ω → Path E) (n : ℕ) (ω : Ω) : Path E :=
  if 0 < signedEvaluationExit X n ω then
    (X ω).comp ⟨fun t => min t (signedEvaluationExit X n ω), continuous_id.min continuous_const⟩
  else ContinuousMap.const Time signedOneState

theorem signedStoppedEvaluationPath_apply_of_pos {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (ω : Ω) (t : Time) (h : 0 < signedEvaluationExit X n ω) :
    signedStoppedEvaluationPath X n ω t = X ω (min t (signedEvaluationExit X n ω)) := by
  simp only [signedStoppedEvaluationPath, ite_eq_left h, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]

theorem signedStoppedEvaluationPath_apply_of_not_pos {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (ω : Ω) (t : Time) (h : ¬ 0 < signedEvaluationExit X n ω) :
    signedStoppedEvaluationPath X n ω t = signedOneState := by
  simp only [signedStoppedEvaluationPath, ite_eq_right h, ContinuousMap.const_apply]

theorem signedStoppedEvaluationPath_mem_sublevel {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (ω : Ω) (t : Time) : signedSize (signedStoppedEvaluationPath X n ω t) ≤ n := by
  by_cases h : 0 < signedEvaluationExit X n ω
  · rw [signedStoppedEvaluationPath_apply_of_pos X n ω t h]
    exact signedEvaluation_memSublevel X n ω h (min_le_right _ _)
  · simp [signedStoppedEvaluationPath_apply_of_not_pos X n ω t h]

theorem signedEvaluationExit_pos_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    MeasurableSet[F 0] {ω | 0 < signedEvaluationExit X n ω} := by
  simpa only [WithTop.coe_lt_coe] using (isStoppingTime_signedEvaluationExit hX n).measurableSet_gt 0

/-- A signed state observation used as a density up to the finite exit. The
density vanishes everywhere on samples whose exit is zero. -/
def signedStoppedDensity {Ω : Type} (X : Ω → Path E) (n : ℕ) (G : E → ℝ) : Process Ω ℝ :=
  fun t ω => if 0 < signedEvaluationExit X n ω then
    traceCutoffDensity (fun r p => G (X p r)) (signedEvaluationExit X n) t ω else 0

theorem signedStoppedDensity_apply {Ω : Type} (X : Ω → Path E) (n : ℕ) (G : E → ℝ)
    (t : Time) (ω : Ω) : signedStoppedDensity X n G t ω =
      if 0 < signedEvaluationExit X n ω ∧ t ≤ signedEvaluationExit X n ω then G (X ω t) else 0 := by
  by_cases h : 0 < signedEvaluationExit X n ω <;> simp [signedStoppedDensity, traceCutoffDensity, h]

private theorem signedObservation_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : E → Y} (hG : Continuous G) :
    StronglyAdapted F (fun t ω => G (X ω t)) := by
  intro t
  have ha : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 t
  exact (hG.measurable.comp ha).stronglyMeasurable

theorem signedStoppedDensity_progressive {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (n : ℕ) {G : E → ℝ} (hG : Continuous G) : IsStronglyProgressive F (signedStoppedDensity X n G) := by
  have hbase := (signedObservation_stronglyAdapted hX hG).isStronglyProgressive_of_continuous
    (fun ω => hG.comp (X ω).continuous)
  have hcut := traceCutoffDensity_progressive hbase (signedEvaluationExit X n)
    (isStoppingTime_signedEvaluationExit hX n)
  intro T
  have hA : MeasurableSet[F T] {ω : Ω | 0 < signedEvaluationExit X n ω} :=
    F.mono bot_le _ (signedEvaluationExit_pos_measurable hX n)
  let : MeasurableSpace Ω := F T
  exact (Measurable.ite (hA.preimage (measurable_snd : Measurable (Prod.snd : Iic T × Ω → Ω)))
    (hcut T).measurable measurable_const).stronglyMeasurable

/-- Time integration of the cutoff density is exactly stopping the original
primitive, including the inactive samples with zero exit. -/
theorem primitive_signedStoppedDensity {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (G : E → ℝ) (t : Time) (ω : Ω) :
    primitive (signedStoppedDensity X n G) t ω =
      timeIntegral (fun r => G (X ω r)) (min t (signedEvaluationExit X n ω)) := by
  by_cases h : 0 < signedEvaluationExit X n ω
  · simp only [primitive, signedStoppedDensity, ite_eq_left h]
    exact timeIntegral_traceCutoffDensity (fun r p => G (X p r)) (signedEvaluationExit X n) t ω
  · have h0 : signedEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [primitive, signedStoppedDensity, h0, timeIntegral]

private theorem stoppedProcess_finite_apply {Ω A : Type} (Y : Process Ω A) (ρ : Ω → Time)
    (t : Time) (ω : Ω) : stoppedProcess Y (fun p => (ρ p : WithTop Time)) t ω =
      Y (min t (ρ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- The real finite vector at the signed spectral arguments. -/
def signedStoppedEvaluation {Ω : Type} {k : ℕ} (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) :
    Process Ω ((Fin k × Bool) → ℝ) :=
  fun t ω i => signedEvaluationValue (signedStoppedEvaluationPath X n ω t) (z i.1) i.2

def signedStoppedDrift {Ω : Type} {k : ℕ} (a b : ℝ) (X : Ω → Path E) (n : ℕ)
    (z : Fin k → ℂ) (i : Fin k × Bool) : Process Ω ℝ :=
  signedStoppedDensity X n (fun g => signedEvaluationDrift a b g (z i.1) i.2)

def signedStoppedCovariance {Ω : Type} {k : ℕ} (X : Ω → Path E) (n : ℕ)
    (z : Fin k → ℂ) (i j : Fin k × Bool) : Process Ω ℝ :=
  signedStoppedDensity X n (fun g => signedEvaluationBracketDensity g (z i.1) (z j.1) i.2 j.2)

theorem signedStoppedEvaluation_apply_of_pos_le {Ω : Type} {k : ℕ}
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (i : Fin k × Bool) (t : Time) (ω : Ω)
    (hpos : 0 < signedEvaluationExit X n ω) (ht : t ≤ signedEvaluationExit X n ω) :
    signedStoppedEvaluation X n z t ω i = signedEvaluationValue (X ω t) (z i.1) i.2 := by
  simp only [signedStoppedEvaluation, signedStoppedEvaluationPath_apply_of_pos X n ω t hpos,
    min_eq_left ht]

theorem signedStoppedDrift_apply_of_pos_le {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (i : Fin k × Bool) (t : Time) (ω : Ω)
    (hpos : 0 < signedEvaluationExit X n ω) (ht : t ≤ signedEvaluationExit X n ω) :
    signedStoppedDrift a b X n z i t ω = signedEvaluationDrift a b (X ω t) (z i.1) i.2 := by
  rw [signedStoppedDrift, signedStoppedDensity_apply, ite_eq_left ⟨hpos, ht⟩]

theorem signedStoppedCovariance_apply_of_pos_le {Ω : Type} {k : ℕ}
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (i j : Fin k × Bool) (t : Time) (ω : Ω)
    (hpos : 0 < signedEvaluationExit X n ω) (ht : t ≤ signedEvaluationExit X n ω) :
    signedStoppedCovariance X n z i j t ω =
      signedEvaluationBracketDensity (X ω t) (z i.1) (z j.1) i.2 j.2 := by
  rw [signedStoppedCovariance, signedStoppedDensity_apply, ite_eq_left ⟨hpos, ht⟩]

theorem signedStoppedEvaluation_coordinateResidual {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (i : Fin k × Bool) :
    coordinateResidual (signedStoppedEvaluation X n z) (signedStoppedDrift a b X n z) i =
      stoppedProcess (signedEvaluationResidual a b X (z i.1) i.2)
        (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  funext t ω
  rw [stoppedProcess_finite_apply, signedEvaluationResidual_eq]
  by_cases h : 0 < signedEvaluationExit X n ω
  · simp only [coordinateResidual, signedStoppedEvaluation, signedStoppedDrift,
      primitive_signedStoppedDensity, signedStoppedEvaluationPath_apply_of_pos X n ω _ h]
    rw [min_eq_left (show (0 : Time) ≤ signedEvaluationExit X n ω from bot_le)]
  · have h0 : signedEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [coordinateResidual, signedStoppedEvaluation, signedStoppedDrift, primitive_signedStoppedDensity,
      signedStoppedEvaluationPath_apply_of_not_pos X n ω _ h, h0, timeIntegral]

theorem signedStoppedCovariance_primitive {Ω : Type} {k : ℕ} (X : Ω → Path E) (n : ℕ)
    (z : Fin k → ℂ) (i j : Fin k × Bool) : primitive (signedStoppedCovariance X n z i j) =
      stoppedProcess (signedEvaluationBracket X (z i.1) (z j.1) i.2 j.2)
        (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  funext t ω
  rw [signedStoppedCovariance, primitive_signedStoppedDensity, stoppedProcess_finite_apply]
  rfl

/-- The finite-dimensional compensated product is the stopped realification
of the original complex compensators. -/
theorem signedStoppedEvaluation_compensated_eq_stopped {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (i j : Fin k × Bool) :
    (fun t => coordinateResidual (signedStoppedEvaluation X n z) (signedStoppedDrift a b X n z) i t *
      coordinateResidual (signedStoppedEvaluation X n z) (signedStoppedDrift a b X n z) j t -
        primitive (signedStoppedCovariance X n z i j) t) =
    stoppedProcess (fun t ω => signedEvaluationResidual a b X (z i.1) i.2 t ω *
      signedEvaluationResidual a b X (z j.1) j.2 t ω - signedEvaluationBracket X (z i.1) (z j.1) i.2 j.2 t ω)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  simp_rw [signedStoppedEvaluation_coordinateResidual, signedStoppedCovariance_primitive]
  rfl

theorem signedStoppedEvaluation_continuous {Ω : Type} {k : ℕ}
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (ω : Ω) :
    Continuous (fun t => signedStoppedEvaluation X n z t ω) :=
  (continuous_pi (fun i : Fin k × Bool => continuous_signedEvaluationValue (z i.1) i.2)).comp
    (signedStoppedEvaluationPath X n ω).continuous

theorem signedStoppedEvaluation_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (n : ℕ) {k : ℕ} (z : Fin k → ℂ) : StronglyAdapted F (signedStoppedEvaluation X n z) := by
  let H (g : E) (i : Fin k × Bool) : ℝ := signedEvaluationValue g (z i.1) i.2
  have hH : Continuous H := continuous_pi (fun i => continuous_signedEvaluationValue (z i.1) i.2)
  have hstop := (signedObservation_stronglyAdapted hX hH).stoppedProcess
    (fun ω => hH.comp (X ω).continuous) (isStoppingTime_signedEvaluationExit hX n)
  intro t
  have he : signedStoppedEvaluation X n z t = fun ω => if 0 < signedEvaluationExit X n ω then
      stoppedProcess (fun r p => H (X p r)) (fun p => (signedEvaluationExit X n p : WithTop Time)) t ω
      else H signedOneState := by
    funext ω i
    by_cases h : 0 < signedEvaluationExit X n ω
    · simp only [ite_eq_left h, stoppedProcess_finite_apply, signedStoppedEvaluation,
        signedStoppedEvaluationPath_apply_of_pos X n ω t h, H]
    · simp only [ite_eq_right h, signedStoppedEvaluation,
        signedStoppedEvaluationPath_apply_of_not_pos X n ω t h, H]
  rw [he]
  have hAt : MeasurableSet[F t] {ω : Ω | 0 < signedEvaluationExit X n ω} :=
    F.mono bot_le _ (signedEvaluationExit_pos_measurable hX n)
  let : MeasurableSpace Ω := F t
  exact (Measurable.ite hAt (hstop t).measurable measurable_const).stronglyMeasurable

private theorem signedStoppedDensity_bounded {Ω I : Type} [Fintype I]
    (X : Ω → Path E) (n : ℕ) (G : I → E → ℝ) (hG : ∀ i, Continuous (G i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t ω, ‖signedStoppedDensity X n (G i) t ω‖ ≤ C := by
  have hC : Continuous (fun g => fun i => G i g) := continuous_pi hG
  obtain ⟨B, hB⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun i t ω => ?_⟩
  rw [signedStoppedDensity_apply]
  split_ifs with h
  · exact (norm_le_pi_norm (fun j => G j (X ω t)) i).trans
      ((hB _ (signedEvaluation_memSublevel X n ω h.1 h.2)).trans (le_max_left _ _))
  · simpa only [norm_zero] using le_max_right B 0

theorem norm_primitive_signedStoppedDensity_le {Ω : Type} (X : Ω → Path E)
    (n : ℕ) (G : E → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ t ω, ‖signedStoppedDensity X n G t ω‖ ≤ C) (t : Time) (ω : Ω) :
    ‖primitive (signedStoppedDensity X n G) t ω‖ ≤ C * n := by
  let r := min t (signedEvaluationExit X n ω)
  have he : primitive (signedStoppedDensity X n G) t ω =
      primitive (signedStoppedDensity X n G) r ω := by
    simp only [primitive_signedStoppedDensity, r, min_assoc, min_self]
  calc
    _ = ‖primitive (signedStoppedDensity X n G) r ω‖ := congrArg norm he
    _ ≤ C * |(r : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hB x.toNNReal ω)
    _ = C * (r : ℝ) := by rw [sub_zero, abs_of_nonneg r.coe_nonneg]
    _ ≤ C * n := by
      apply mul_le_mul_of_nonneg_left ?_ hC
      exact_mod_cast (min_le_right t (signedEvaluationExit X n ω)).trans
        (amplitudeExit_le (signedSizePath (X ω)) n)

/-- The common size stop yields bounded Itô data for any finite family of
complex evaluations, expressed in their real and imaginary coordinates. -/
theorem signedStoppedEvaluation_boundedItoData {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (n : ℕ) {k : ℕ} (z : Fin k → ℂ) :
    ∃ K : Set ((Fin k × Bool) → ℝ), IsCompact K ∧ Convex ℝ K ∧
      BoundedItoData (P : Measure Ω) F (signedStoppedEvaluation X n z)
        (signedStoppedDrift a b X n z) (signedStoppedCovariance X n z) K := by
  let I := Fin k × Bool
  let H (g : E) (i : I) := signedEvaluationValue g (z i.1) i.2
  have hH : Continuous H := continuous_pi (fun i => continuous_signedEvaluationValue (z i.1) i.2)
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hH.continuousOn
  let B := max C 0
  have hstate (t : Time) (ω : Ω) : ‖signedStoppedEvaluation X n z t ω‖ ≤ B :=
    (hC _ (signedStoppedEvaluationPath_mem_sublevel X n ω t)).trans (le_max_left _ _)
  let d (i : I) (g : E) := signedEvaluationDrift a b g (z i.1) i.2
  let c (p : I × I) (g : E) := signedEvaluationBracketDensity g (z p.1.1) (z p.2.1) p.1.2 p.2.2
  obtain ⟨D, hD, hd⟩ := signedStoppedDensity_bounded X n d
    (fun i => continuous_signedEvaluationDrift a b (z i.1) i.2)
  obtain ⟨Cq, hCq, hc⟩ := signedStoppedDensity_bounded X n c
    (fun p => continuous_signedEvaluationBracketDensity (z p.1.1) (z p.2.1) p.1.2 p.2.2)
  have hcoord (i : I) (t : Time) (ω : Ω) : ‖signedStoppedEvaluation X n z t ω i‖ ≤ B :=
    (norm_le_pi_norm _ i).trans (hstate t ω)
  refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  refine ⟨signedStoppedEvaluation_stronglyAdapted hX n z, signedStoppedEvaluation_continuous X n z,
    (fun t ω => by simpa only [Metric.mem_closedBall, dist_zero_right] using hstate t ω),
    (fun i => signedStoppedDensity_progressive hX n (continuous_signedEvaluationDrift a b (z i.1) i.2)),
    (fun i j => signedStoppedDensity_progressive hX n
      (continuous_signedEvaluationBracketDensity (z i.1) (z j.1) i.2 j.2)),
    ⟨D, hd⟩, ⟨Cq, fun i j => hc (i, j)⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨B + B + D * n, fun i t ω => ?_⟩
    unfold coordinateResidual
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hcoord i t ω) (hcoord i 0 ω)))
      (norm_primitive_signedStoppedDensity_le X n (d i) hD (hd i) t ω))
  · exact ⟨Cq * n, fun i j t ω => norm_primitive_signedStoppedDensity_le X n (c (i, j))
      hCq (hc (i, j)) t ω⟩
  · intro i
    rw [signedStoppedEvaluation_coordinateResidual]
    exact signedEvaluationResidual_stoppedMartingale hX (z i.1) i.2 n
  · intro i j
    rw [signedStoppedEvaluation_compensated_eq_stopped]
    exact signedEvaluationBracket_stoppedCompensatedMartingale hX (z i.1) (z j.1) i.2 j.2 n

end LaguerrePolyaEvolutions
