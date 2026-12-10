module

public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixScalar
public import InterlacingDiffusions.Reflection.Interlacing
import Mathlib.Tactic

/-! Compact finite-prefix coordinate SDER construction. The physical finite
endpoints in this module are both reflecting. This is a supplied lower-level
construction, not a construction of the lower level or a killed transition law. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Unequal orientation: `n` supplied Y coordinates and `n+1` constructed X
coordinates. Strictness is required only between the walls, not at X/Y contacts.
The finite physical endpoints `a,c` are actual reflecting walls. -/
structure CompactUnequalInput (n : ℕ) (Ω : Type*) where
  a : ℝ
  c : ℝ
  endpoint_separated : a < c
  horizon : ℝ≥0
  Y : Fin n → Ω → C(ℝ≥0, ℝ)
  inside : ∀ j ω t, t ≤ horizon → a < Y j ω t ∧ Y j ω t < c
  ordered : ∀ ω t, t ≤ horizon → StrictMono (fun j => Y j ω t)
  initial : Fin (n + 1) → Ω → ℝ
  initial_domain : ∀ i ω, initial i ω ∈ Icc a c
  initial_interlaces : ∀ ω, unequalInterlaces (fun i => initial i ω) (fun j => Y j ω 0)

/-- Left physical wall for coordinate zero, preceding Y otherwise. -/
def CompactUnequalInput.lower {n Ω} (d : CompactUnequalInput n Ω)
    (i : Fin (n + 1)) (ω : Ω) : C(ℝ≥0, ℝ) :=
  (Fin.cons (ContinuousMap.const _ d.a) (fun j => d.Y j ω) :
    Fin (n + 1) → C(ℝ≥0, ℝ)) i

/-- Following Y for interior coordinates, right physical wall at the last. -/
def CompactUnequalInput.upper {n Ω} (d : CompactUnequalInput n Ω)
    (i : Fin (n + 1)) (ω : Ω) : C(ℝ≥0, ℝ) :=
  (Fin.snoc (fun j => d.Y j ω) (ContinuousMap.const _ d.c) :
    Fin (n + 1) → C(ℝ≥0, ℝ)) i

theorem CompactUnequalInput.wall_separated {n Ω} (d : CompactUnequalInput n Ω) :
    ∀ i ω t, t ≤ d.horizon → d.lower i ω t < d.upper i ω t := by
  intro i ω t ht
  cases n with
  | zero =>
    have hi : i = Fin.last 0 := Fin.ext (by omega)
    subst i
    change d.a < d.c
    exact d.endpoint_separated
  | succ n =>
    refine Fin.cases ?_ (fun k => Fin.lastCases ?_ (fun j => ?_) k) i
    · simpa [lower, upper] using (d.inside (0 : Fin (n + 1)) ω t ht).1
    · simpa [lower, upper] using (d.inside (Fin.last n) ω t ht).2
    · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      simp only [lower, upper, he, Fin.snoc_castSucc]
      exact d.ordered ω t ht j.castSucc_lt_succ

theorem CompactUnequalInput.wall_domain {n Ω} (d : CompactUnequalInput n Ω) :
    ∀ i ω t, t ≤ d.horizon → d.a ≤ d.lower i ω t ∧ d.upper i ω t ≤ d.c := by
  intro i ω t ht
  constructor
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [lower]
    · simpa [lower] using (d.inside j ω t ht).1.le
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [upper]
    · simpa [upper] using (d.inside j ω t ht).2.le

theorem CompactUnequalInput.initial_between {n Ω} (d : CompactUnequalInput n Ω) :
    ∀ i ω, d.lower i ω 0 ≤ d.initial i ω ∧ d.initial i ω ≤ d.upper i ω 0 := by
  intro i ω
  constructor
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [lower] using (d.initial_domain 0 ω).1
    · simpa [lower, InterlacingDiffusions.upper] using (d.initial_interlaces ω j).2
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [upper] using (d.initial_domain (Fin.last n) ω).2
    · simpa [upper, InterlacingDiffusions.lower] using (d.initial_interlaces ω j).1

theorem CompactUnequalInput.walls_adapted {n Ω} {mΩ : MeasurableSpace Ω}
    (d : CompactUnequalInput n Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (hY : ∀ j, Adapted ℱ (fun t ω => d.Y j ω t)) :
    ∀ i, Adapted ℱ (fun t ω => d.lower i ω t) ∧
      Adapted ℱ (fun t ω => d.upper i ω t) := by
  intro i
  constructor
  · refine Fin.cases ?_ (fun j => ?_) i
    · intro t
      simpa [lower] using (measurable_const : Measurable[ℱ t] (fun _ : Ω => d.a))
    · simpa [lower] using hY _
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · intro t
      simpa [upper] using (measurable_const : Measurable[ℱ t] (fun _ : Ω => d.c))
    · simpa [upper] using hY _

/-- Actual coordinate family. Each coordinate carries the canonical original
coefficient equation; the shared filtration is part of its type. Geometry and
initial conditions here hold for every sample, including weak X/Y contact. -/
structure CompactUnequalPrefixResult {n Ω} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (d : CompactUnequalInput n Ω)
    (B : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) where
  data : Fin (n + 1) → Ω → Reflection.GlobalData
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (d.lower i) (d.upper i) (fun _ => d.horizon)
  path_eq : ∀ i, (equation i).path = additiveReflectedPath (data i)
  lower_eq : ∀ i, (equation i).lowerPush = additiveReflectedLower (data i)
  upper_eq : ∀ i, (equation i).upperPush = additiveReflectedUpper (data i)
  walls : ∀ i ω, (data i ω).lower = Reflection.stoppedContinuous (d.lower i ω) d.horizon ∧
    (data i ω).upper = Reflection.stoppedContinuous (d.upper i ω) d.horizon
  initial : ∀ i ω, (equation i).path 0 ω = d.initial i ω
  domain : ∀ i ω t, (equation i).path t ω ∈ Icc d.a d.c
  continuous : ∀ ω, Continuous (fun t i => (equation i).path t ω)
  adapted : StronglyAdapted ℱ (fun t ω i => (equation i).path t ω)
  interlaces : ∀ ω t, t ≤ d.horizon →
    unequalInterlaces (fun i => (equation i).path t ω) (fun j => d.Y j ω t)

/-- Construct all actual X coordinates using the common filtration and the
original compact-domain coefficients. Both finite physical endpoints reflect.
No relation between distinct Brownian coordinates is needed for this result. -/
theorem exists_compact_unequal_interlacing_prefix {n Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (d : CompactUnequalInput n Ω)
    (B : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb : ℝ≥0)
    (hbL : LipschitzOnWith Lb b (Icc d.a d.c)) (hσ : ContinuousOn σ (Icc d.a d.c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc d.a d.c, ∀ y ∈ Icc d.a d.c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hξa : ∀ i, StronglyMeasurable[ℱ 0] (d.initial i))
    (hYa : ∀ j, Adapted ℱ (fun t ω => d.Y j ω t)) :
    Nonempty (CompactUnequalPrefixResult P d B hB ℱ hBa hind σ b) := by
  have hwa := d.walls_adapted ℱ hYa
  choose D S hpath hlower hupper hwall hinit hdom using fun i =>
    exists_compact_reflected_prefix_equation (hB i) ℱ (hBa i) (hind i) hnull
      b σ d.a d.c d.endpoint_separated.le Lb hbL hσ hρ K hnoise
      (d.initial i) (hξa i) (d.lower i) (d.upper i) (hwa i).1 (hwa i).2
      d.horizon (d.wall_separated i)
      (fun ω => (d.initial_between i ω).1) (fun ω => (d.initial_between i ω).2)
      (d.wall_domain i)
  refine ⟨{
    data := D
    equation := S
    path_eq := hpath
    lower_eq := hlower
    upper_eq := hupper
    walls := hwall
    initial := hinit
    domain := hdom
    continuous := ?_
    adapted := ?_
    interlaces := ?_ }⟩
  · intro ω
    apply continuous_pi
    intro i
    rw [hpath i]
    exact (Reflection.globalMap (D i ω)).continuous
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((S i).adapted t).measurable).stronglyMeasurable
  · intro ω t ht j
    constructor
    · change (S j.castSucc).path t ω ≤ d.Y j ω t
      have h := (Reflection.globalSolution (D j.castSucc ω)).upper_bound t
      rw [hpath j.castSucc]
      change additiveReflectedPath (D j.castSucc) t ω ≤ _
      change additiveReflectedPath (D j.castSucc) t ω ≤ (D j.castSucc ω).upper t at h
      rw [(hwall j.castSucc ω).2] at h
      simpa only [Reflection.stoppedContinuous_apply, min_eq_left ht,
        CompactUnequalInput.upper, Fin.snoc_castSucc] using h
    · change d.Y j ω t ≤ (S j.succ).path t ω
      have h := (Reflection.globalSolution (D j.succ ω)).lower_bound t
      rw [hpath j.succ]
      change _ ≤ additiveReflectedPath (D j.succ) t ω
      change (D j.succ ω).lower t ≤ additiveReflectedPath (D j.succ) t ω at h
      rw [(hwall j.succ ω).1] at h
      simpa only [Reflection.stoppedContinuous_apply, min_eq_left ht,
        CompactUnequalInput.lower, Fin.cons_succ] using h


section Consequences
variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {d : CompactUnequalInput n Ω}
  {B : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ}

/-- All-sample actual regulator geometry. Physical endpoint contacts are
retained as contacts with the corresponding constant wall, rather than being
incorrectly reclassified as contacts with a Y coordinate. -/
theorem CompactUnequalPrefixResult.actual_geometry
    (S : CompactUnequalPrefixResult P d B hB ℱ hBa hind σ b) :
    ∀ i ω,
      Continuous ((S.equation i).lowerPush ω) ∧
      Continuous ((S.equation i).upperPush ω) ∧
      (S.equation i).lowerPush ω 0 = 0 ∧ (S.equation i).upperPush ω 0 = 0 ∧
      (∀ t, d.lower i ω (min t d.horizon) ≤ (S.equation i).path t ω ∧
        (S.equation i).path t ω ≤ d.upper i ω (min t d.horizon)) ∧
      (∀ᵐ t ∂((S.equation i).lowerPush ω).measure,
        (S.equation i).path t ω = d.lower i ω (min t d.horizon)) ∧
      (∀ᵐ t ∂((S.equation i).upperPush ω).measure,
        (S.equation i).path t ω = d.upper i ω (min t d.horizon)) := by
  intro i ω
  rw [S.path_eq i, S.lower_eq i, S.upper_eq i]
  let A := Reflection.globalSolution (S.data i ω)
  refine ⟨A.continuous_lower, A.continuous_upper, A.lower_zero, A.upper_zero, ?_, ?_, ?_⟩
  · intro t
    have hl := A.lower_bound t
    have hu := A.upper_bound t
    change (S.data i ω).lower t ≤ additiveReflectedPath (S.data i) t ω at hl
    change additiveReflectedPath (S.data i) t ω ≤ (S.data i ω).upper t at hu
    rw [(S.walls i ω).1] at hl
    rw [(S.walls i ω).2] at hu
    exact ⟨hl, hu⟩
  · have h := A.ae_lower_contact
    change ∀ᵐ t ∂(additiveReflectedLower (S.data i) ω).measure,
      additiveReflectedPath (S.data i) t ω = (S.data i ω).lower t at h
    simpa only [(S.walls i ω).1, Reflection.stoppedContinuous_apply] using h
  · have h := A.ae_upper_contact
    change ∀ᵐ t ∂(additiveReflectedUpper (S.data i) ω).measure,
      additiveReflectedPath (S.data i) t ω = (S.data i ω).upper t at h
    simpa only [(S.walls i ω).2, Reflection.stoppedContinuous_apply] using h

/-- One common probability-one event carries every coordinate's original
coefficient identities and its canonical integral equation, at all prefix
times. The finite intersection does not require independence. -/
theorem CompactUnequalPrefixResult.common_prefix_equations
    (S : CompactUnequalPrefixResult P d B hB ℱ hBa hind σ b) :
    ∀ᵐ ω ∂P, ∀ i, ∀ t, t ≤ d.horizon →
      (S.equation i).noise t ω = σ ((S.equation i).path t ω) ∧
      (S.equation i).drift t ω = b ((S.equation i).path t ω) ∧
      (S.equation i).path t ω - (S.equation i).path 0 ω -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), (S.equation i).drift r.toNNReal ω) -
        ((S.equation i).lowerPush ω t - (S.equation i).upperPush ω t) =
          continuousLocalIto (hB i) ℱ (hBa i) (hind i)
            (S.equation i).noise (S.equation i).noise_adapted
            (S.equation i).noise_continuous t ω := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(S.equation i).noise_prefix, (S.equation i).drift_prefix,
    (S.equation i).integral_equation] with ω hn hb he t ht
  exact ⟨hn t ht, hb t ht, he t ht⟩

end Consequences

end InterlacingDiffusions.Stochastic
