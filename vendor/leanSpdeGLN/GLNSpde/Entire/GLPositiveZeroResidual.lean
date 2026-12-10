import GLNSpde.Entire.GLPositiveFixedContourMartingale
import GLNSpde.Entire.HuaPickrellZeroResidual

/-! The canonical positive reciprocal-zero residual in (59), with drift and
bracket primitives in the original entire-path filtration. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

private instance : MetrizableSpace LPPlus :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LPPlus → Entire))).metrizableSpace

private instance : SecondCountableTopology LPPlus :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LPPlus → Entire))).secondCountableTopology

/-- The positive (i)-th zero in canonical entire coordinates. -/
def glPositiveZeroState (i : ℕ) (f : LPPlus) : ℝ :=
  glReciprocalZero (positiveCanonicalHomeomorph.symm f) i

theorem measurable_glPositiveZeroState (i : ℕ) : Measurable (glPositiveZeroState i) :=
  ((continuous_apply i).comp ((continuous_fst.comp continuous_subtype_val).comp
    positiveCanonicalHomeomorph.symm.continuous)).measurable.inv

theorem stronglyAdapted_glReciprocalZeroOnPath (i : ℕ) :
    StronglyAdapted pathFiltration (fun t (p : Path LPPlus) => glReciprocalZeroOnPath p i t) :=
  fun t => ((measurable_glPositiveZeroState i).comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

private theorem enhancedInteraction_eq_zeroParameter (a : ISDE.OmegaPlus) (i : ℕ) :
    ISDE.enhancedInteraction a i = ISDE.enhancedParticleDrift 0 i a := by
  simp only [ISDE.enhancedParticleDrift, zero_div, neg_zero, zero_mul, zero_add]

def glPositiveZeroStateDrift (θ : ℝ) (i : ℕ) (f : LPPlus) : ℝ :=
  glContourZeroDrift θ (positiveCanonicalHomeomorph.symm f) i

theorem measurable_glPositiveZeroStateDrift (θ : ℝ) (i : ℕ) :
    Measurable (glPositiveZeroStateDrift θ i) := by
  unfold glPositiveZeroStateDrift glContourZeroDrift
  simp_rw [enhancedInteraction_eq_zeroParameter]
  have hu := measurable_glPositiveZeroState i
  exact (hu.const_mul _).sub ((hu.pow_const 2).mul
    ((ISDE.measurable_enhancedParticleDrift 0 i).comp
      (positiveISDEOmegaHomeomorph.continuous.comp positiveCanonicalHomeomorph.symm.continuous).measurable))

def glPositiveZeroDrift (θ : ℝ) (i : ℕ) (t : Time) (p : Path LPPlus) : ℝ :=
  glPositiveZeroStateDrift θ i (p t)

theorem stronglyAdapted_glPositiveZeroDrift (θ : ℝ) (i : ℕ) :
    StronglyAdapted pathFiltration (glPositiveZeroDrift θ i) :=
  fun t => ((measurable_glPositiveZeroStateDrift θ i).comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

theorem continuous_glPositiveZeroDrift (θ : ℝ) {p : Path LPPlus}
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i : ℕ) :
    Continuous (fun t => glPositiveZeroDrift θ i t p) := by
  have hu := continuous_glReciprocalZeroOnPath p hp i
  let v (t : Time) := positiveISDEOmega (positiveCanonicalHomeomorph.symm (p t))
  have hv : Continuous v := positiveISDEOmegaHomeomorph.continuous.comp
    (positiveCanonicalHomeomorph.symm.continuous.comp p.continuous)
  have hI := (ISDE.continuousOn_enhancedParticleDrift 0 i).comp_continuous hv (fun t =>
    ⟨(hp t).2 i, fun j hj h => hj ((hp t).1.injective h)⟩)
  unfold glPositiveZeroDrift glPositiveZeroStateDrift
  simp_rw [glContourZeroDrift, enhancedInteraction_eq_zeroParameter]
  exact (hu.const_mul (1 - θ / 2)).sub ((hu.pow 2).mul hI)

/-- The contour covariance in (59) has coefficient one on the diagonal. -/
def glPositiveZeroStateBracketDensity (i j : ℕ) (f : LPPlus) : ℝ :=
  if i = j then glPositiveZeroState i f ^ 2 else 0

theorem measurable_glPositiveZeroStateBracketDensity (i j : ℕ) :
    Measurable (glPositiveZeroStateBracketDensity i j) := by
  change Measurable (fun f => if i = j then glPositiveZeroState i f ^ 2 else 0)
  by_cases hij : i = j
  · simpa only [glPositiveZeroStateBracketDensity, ite_eq_left hij] using
      (measurable_glPositiveZeroState i).pow_const 2
  · simpa only [glPositiveZeroStateBracketDensity, ite_eq_right hij] using
      (measurable_const : Measurable (fun _ : LPPlus => (0 : ℝ)))

def glPositiveZeroBracketDensity (i j : ℕ) (t : Time) (p : Path LPPlus) : ℝ :=
  glPositiveZeroStateBracketDensity i j (p t)

theorem glPositiveZeroBracketDensity_eq (i j : ℕ) (t : Time) (p : Path LPPlus) :
    glPositiveZeroBracketDensity i j t p = if i = j then glReciprocalZeroOnPath p i t ^ 2 else 0 := rfl

theorem stronglyAdapted_glPositiveZeroBracketDensity (i j : ℕ) :
    StronglyAdapted pathFiltration (glPositiveZeroBracketDensity i j) :=
  fun t => ((measurable_glPositiveZeroStateBracketDensity i j).comp
    (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

theorem continuous_glPositiveZeroBracketDensity {p : Path LPPlus}
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i j : ℕ) :
    Continuous (fun t => glPositiveZeroBracketDensity i j t p) := by
  by_cases hij : i = j
  · have hc : Continuous (fun t => glReciprocalZeroOnPath p i t ^ 2) :=
      (continuous_glReciprocalZeroOnPath p hp i).pow 2
    simpa only [glPositiveZeroBracketDensity_eq, ite_eq_left hij] using hc
  · simpa only [glPositiveZeroBracketDensity_eq, ite_eq_right hij] using
      (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))

/-- The reciprocal zero minus its initial value and integrated drift. -/
def glPositiveZeroResidual (θ : ℝ) (i : ℕ) (t : Time) (p : Path LPPlus) : ℝ :=
  glReciprocalZeroOnPath p i t - glReciprocalZeroOnPath p i 0 -
    timeIntegral (fun r => glPositiveZeroDrift θ i r p) t

def glPositiveZeroBracket (i j : ℕ) (t : Time) (p : Path LPPlus) : ℝ :=
  timeIntegral (fun r => glPositiveZeroBracketDensity i j r p) t

@[simp]
theorem glPositiveZeroResidual_zero (θ : ℝ) (i : ℕ) (p : Path LPPlus) :
    glPositiveZeroResidual θ i 0 p = 0 := by simp [glPositiveZeroResidual, timeIntegral]

@[simp]
theorem glPositiveZeroBracket_zero (i j : ℕ) (p : Path LPPlus) :
    glPositiveZeroBracket i j 0 p = 0 := by simp [glPositiveZeroBracket, timeIntegral]

theorem stronglyAdapted_glPositiveZeroDriftPrimitive (θ : ℝ) (i : ℕ) :
    StronglyAdapted pathFiltration
      (fun t p => timeIntegral (fun r => glPositiveZeroDrift θ i r p) t) :=
  stronglyAdapted_stateTimeIntegral (measurable_glPositiveZeroStateDrift θ i)

theorem stronglyAdapted_glPositiveZeroResidual (θ : ℝ) (i : ℕ) :
    StronglyAdapted pathFiltration (glPositiveZeroResidual θ i) :=
  ((stronglyAdapted_glReciprocalZeroOnPath i).sub
      (fun _ => (stronglyAdapted_glReciprocalZeroOnPath i 0).mono (pathFiltration.mono zero_le))).sub
    (stronglyAdapted_glPositiveZeroDriftPrimitive θ i)

theorem stronglyAdapted_glPositiveZeroBracket (i j : ℕ) :
    StronglyAdapted pathFiltration (glPositiveZeroBracket i j) :=
  stronglyAdapted_stateTimeIntegral (measurable_glPositiveZeroStateBracketDensity i j)

theorem continuous_glPositiveZeroResidual (θ : ℝ) {p : Path LPPlus}
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i : ℕ) :
    Continuous (fun t => glPositiveZeroResidual θ i t p) :=
  ((continuous_glReciprocalZeroOnPath p hp i).sub continuous_const).sub
    (continuous_timeIntegral_of_continuous (continuous_glPositiveZeroDrift θ hp i))

theorem continuous_glPositiveZeroBracket {p : Path LPPlus}
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i j : ℕ) :
    Continuous (fun t => glPositiveZeroBracket i j t p) :=
  continuous_timeIntegral_of_continuous (continuous_glPositiveZeroBracketDensity hp i j)

theorem glPositiveZeroRates_ae_intervalIntegrable (θ : ℝ) (μ : PathLaw LPPlus)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) :
    ∀ᵐ p ∂μ.toMeasure,
      (∀ i (a b : ℝ), IntervalIntegrable
        (fun r => glPositiveZeroDrift θ i r.toNNReal p) volume a b) ∧
      ∀ i j (a b : ℝ), IntervalIntegrable
        (fun r => glPositiveZeroBracketDensity i j r.toNNReal p) volume a b := by
  filter_upwards [hStrict] with p hp
  exact ⟨fun i a b => ((continuous_glPositiveZeroDrift θ hp i).comp
    continuous_real_toNNReal).intervalIntegrable a b,
    fun i j a b => ((continuous_glPositiveZeroBracketDensity hp i j).comp
      continuous_real_toNNReal).intervalIntegrable a b⟩

/-- All positive reciprocal-zero processes have continuous versions with
all labels and times identified on one event in the relative filtration. -/
theorem exists_glPositiveZeroProcessVersions (θ : ℝ) (μ : PathLaw LPPlus)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) :
    ∃ (X J : ℕ → Path LPPlus → Path ℝ) (A : ℕ → ℕ → Path LPPlus → Path ℝ),
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => X i p t)) ∧
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => J i p t)) ∧
      (∀ i j, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => A i j p t)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        (∀ i, X i p t = glReciprocalZeroOnPath p i t ∧ J i p t = glPositiveZeroResidual θ i t p) ∧
        ∀ i j, A i j p t = glPositiveZeroBracket i j t p := by
  have hX (i : ℕ) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_glReciprocalZeroOnPath i)
    (hStrict.mono fun p hp => continuous_glReciprocalZeroOnPath p hp i)
  have hJ (i : ℕ) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_glPositiveZeroResidual θ i)
    (hStrict.mono fun _ hp => continuous_glPositiveZeroResidual θ hp i)
  have hA (i j : ℕ) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_glPositiveZeroBracket i j)
    (hStrict.mono fun _ hp => continuous_glPositiveZeroBracket hp i j)
  choose X hXa hXe using hX
  choose J hJa hJe using hJ
  choose A hAa hAe using hA
  refine ⟨X, J, A, hXa, hJa, hAa, ?_⟩
  filter_upwards [ae_all_iff.mpr hXe, ae_all_iff.mpr hJe,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAe i))] with p pX pJ pA t
  exact ⟨fun i => ⟨pX i t, pJ i t⟩, fun i j => pA i j t⟩

theorem exists_glPositiveZeroDriftVersions (θ : ℝ) (μ : PathLaw LPPlus)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) :
    ∃ D : ℕ → Path LPPlus → Path ℝ,
      (∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => D i p t)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ i t, D i p t = glPositiveZeroDrift θ i t p := by
  have hD (i : ℕ) := exists_relativeContinuousProcessVersion _
    (stronglyAdapted_glPositiveZeroDrift θ i)
    (hStrict.mono fun _ hp => continuous_glPositiveZeroDrift θ hp i)
  choose D hDa hDe using hD
  exact ⟨D, hDa, ae_all_iff.mpr hDe⟩

/-- The fixed contour's real residual is the masked increment of the
canonical positive zero residual. -/
theorem glFixedContourRootResidual_eq_zeroIncrement (θ : ℝ) {p : Path LPPlus}
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i : ℕ)
    (a : Path LPPlus → Time) (b : Time → Path LPPlus → Time) (E : Set (Path LPPlus)) (t : Time) :
    glFixedContourRootResidual θ id i a b E t p =
      E.indicator (fun q => glPositiveZeroResidual θ i (b t q) q -
        glPositiveZeroResidual θ i (a q) q) p := by
  by_cases hE : p ∈ E
  · have hD := timeIntegral_sub_of_continuous (continuous_glPositiveZeroDrift θ hp i) (a p) (b t p)
    rw [glFixedContourRootResidual, indicator_of_mem hE, indicator_of_mem hE]
    simp only [id_eq, glPositiveZeroResidual]
    simp only [glPositiveZeroDrift, glPositiveZeroStateDrift] at hD ⊢
    linarith only [hD]
  · simp [glFixedContourRootResidual, indicator_of_notMem hE]

/-- The fixed contour's compensator is the masked increment of the
canonical primitive, with the same coefficient-one diagonal. -/
theorem glFixedContourRootCompensator_eq_zeroIncrement {p : Path LPPlus}
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i j : ℕ)
    (a : Path LPPlus → Time) (b : Time → Path LPPlus → Time) (E : Set (Path LPPlus)) (t : Time) :
    glFixedContourRootCompensator id i j a b E t p =
      E.indicator (fun q => glPositiveZeroBracket i j (b t q) q -
        glPositiveZeroBracket i j (a q) q) p := by
  by_cases hE : p ∈ E
  · rw [glFixedContourRootCompensator, indicator_of_mem hE, indicator_of_mem hE,
      glPositiveZeroBracket, glPositiveZeroBracket,
      timeIntegral_sub_of_continuous (continuous_glPositiveZeroBracketDensity hp i j)]
    by_cases hij : i = j <;>
      simp [id_eq, glPositiveZeroBracketDensity_eq, hij]
  · simp [glFixedContourRootCompensator, indicator_of_notMem hE]

end GLNSpde
