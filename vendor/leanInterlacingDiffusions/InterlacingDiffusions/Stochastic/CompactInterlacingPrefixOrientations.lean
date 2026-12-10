module

public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefix
import Mathlib.Tactic

/-! Further compact supplied-Y coordinate conventions. In the equal convention
only the right physical endpoint is an X reflecting wall. In the greater-Y
convention every X wall is an adjacent supplied Y; no fixed-endpoint X push or
classification of the supplied Y endpoints is asserted. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual finite coordinate family between supplied compact walls. -/
structure CompactCoordinatePrefixFamily {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (a c : ℝ) (T : ℝ≥0)
    (l u : ι → Ω → C(ℝ≥0, ℝ)) (ξ : ι → Ω → ℝ) where
  data : ι → Ω → Reflection.GlobalData
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (l i) (u i) (fun _ => T)
  path_eq : ∀ i, (equation i).path = additiveReflectedPath (data i)
  lower_eq : ∀ i, (equation i).lowerPush = additiveReflectedLower (data i)
  upper_eq : ∀ i, (equation i).upperPush = additiveReflectedUpper (data i)
  walls : ∀ i ω, (data i ω).lower = Reflection.stoppedContinuous (l i ω) T ∧
    (data i ω).upper = Reflection.stoppedContinuous (u i ω) T
  initial : ∀ i ω, (equation i).path 0 ω = ξ i ω
  domain : ∀ i ω t, (equation i).path t ω ∈ Icc a c
  continuous : ∀ ω, Continuous (fun t i => (equation i).path t ω)
  adapted : StronglyAdapted ℱ (fun t ω i => (equation i).path t ω)

/-- Finite assembly of the checked scalar constructor. No joint Brownian
law is claimed; all coordinates are adapted to the same supplied filtration. -/
theorem exists_compact_coordinate_prefix_family {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0)
    (hbL : LipschitzOnWith Lb b (Icc a c)) (hσ : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : ι → Ω → ℝ) (hξa : ∀ i, StronglyMeasurable[ℱ 0] (ξ i))
    (l u : ι → Ω → C(ℝ≥0, ℝ))
    (hl : ∀ i, Adapted ℱ (fun t ω => l i ω t))
    (hu : ∀ i, Adapted ℱ (fun t ω => u i ω t))
    (T : ℝ≥0) (hsep : ∀ i ω t, t ≤ T → l i ω t < u i ω t)
    (hinitL : ∀ i ω, l i ω 0 ≤ ξ i ω) (hinitU : ∀ i ω, ξ i ω ≤ u i ω 0)
    (hwallDomain : ∀ i ω t, t ≤ T → a ≤ l i ω t ∧ u i ω t ≤ c) :
    Nonempty (CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ) := by
  choose D S hpath hlower hupper hwall hinit hdom using fun i =>
    exists_compact_reflected_prefix_equation (hB i) ℱ (hBa i) (hind i) hnull
      b σ a c hac Lb hbL hσ hρ K hnoise (ξ i) (hξa i) (l i) (u i) (hl i) (hu i)
      T (hsep i) (hinitL i) (hinitU i) (hwallDomain i)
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
    adapted := ?_ }⟩
  · intro ω
    apply continuous_pi
    intro i
    rw [hpath i]
    exact (Reflection.globalMap (D i ω)).continuous
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((S i).adapted t).measurable).stronglyMeasurable

/-- Actual lower/upper inequalities from retained reflection data, valid at
every sample and time with the walls frozen after the horizon. -/
theorem CompactCoordinatePrefixFamily.bounds {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {a c : ℝ} {T : ℝ≥0}
    {l u : ι → Ω → C(ℝ≥0, ℝ)} {ξ : ι → Ω → ℝ}
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ) :
    ∀ i ω t, l i ω (min t T) ≤ (S.equation i).path t ω ∧
      (S.equation i).path t ω ≤ u i ω (min t T) := by
  intro i ω t
  rw [S.path_eq i]
  have hl := (Reflection.globalSolution (S.data i ω)).lower_bound t
  have hu := (Reflection.globalSolution (S.data i ω)).upper_bound t
  change (S.data i ω).lower t ≤ additiveReflectedPath (S.data i) t ω at hl
  change additiveReflectedPath (S.data i) t ω ≤ (S.data i ω).upper t at hu
  rw [(S.walls i ω).1] at hl
  rw [(S.walls i ω).2] at hu
  exact ⟨hl, hu⟩

/-- Equal orientation with positive Y size. The last X reflects at the finite
right endpoint; the left physical endpoint is not an X wall. -/
structure CompactEqualInput (n : ℕ) (Ω : Type*) where
  a : ℝ
  c : ℝ
  endpoint_separated : a < c
  horizon : ℝ≥0
  Y : Fin (n + 1) → Ω → C(ℝ≥0, ℝ)
  inside : ∀ j ω t, t ≤ horizon → a < Y j ω t ∧ Y j ω t < c
  ordered : ∀ ω t, t ≤ horizon → StrictMono (fun j => Y j ω t)
  initial : Fin (n + 1) → Ω → ℝ
  initial_domain : ∀ i ω, initial i ω ∈ Icc a c
  initial_interlaces : ∀ ω, equalInterlaces (fun i => initial i ω) (fun j => Y j ω 0)

def CompactEqualInput.upper {n Ω} (d : CompactEqualInput n Ω)
    (i : Fin (n + 1)) (ω : Ω) : C(ℝ≥0, ℝ) :=
  (Fin.snoc (fun j : Fin n => d.Y j.succ ω) (ContinuousMap.const _ d.c) :
    Fin (n + 1) → C(ℝ≥0, ℝ)) i

/-- Greater-Y orientation: n+1 supplied Y and n constructed X. All X walls
are adjacent Y paths, including at the two exterior X coordinates. -/
structure CompactGreaterYInput (n : ℕ) (Ω : Type*) where
  a : ℝ
  c : ℝ
  endpoint_separated : a < c
  horizon : ℝ≥0
  Y : Fin (n + 1) → Ω → C(ℝ≥0, ℝ)
  inside : ∀ j ω t, t ≤ horizon → a < Y j ω t ∧ Y j ω t < c
  ordered : ∀ ω t, t ≤ horizon → StrictMono (fun j => Y j ω t)
  initial : Fin n → Ω → ℝ
  initial_interlaces : ∀ ω,
    greaterYInterlaces (fun i => initial i ω) (fun j => Y j ω 0)

def CompactGreaterYInput.lower {n Ω} (d : CompactGreaterYInput n Ω)
    (i : Fin n) (ω : Ω) : C(ℝ≥0, ℝ) := d.Y i.castSucc ω

def CompactGreaterYInput.upper {n Ω} (d : CompactGreaterYInput n Ω)
    (i : Fin n) (ω : Ω) : C(ℝ≥0, ℝ) := d.Y i.succ ω

/-- Actual equal-size supplied-Y compact prefix with a reflecting right
physical endpoint. No left physical endpoint X regulator is introduced. -/
theorem exists_compact_equal_interlacing_prefix {n Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (d : CompactEqualInput n Ω)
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
    ∃ S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b d.a d.c d.horizon
      d.Y d.upper d.initial,
      ∀ ω t, t ≤ d.horizon →
        equalInterlaces (fun i => (S.equation i).path t ω) (fun j => d.Y j ω t) := by
  have hua (i) : Adapted ℱ (fun t ω => d.upper i ω t) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro t
      simp [CompactEqualInput.upper]
    · simpa [CompactEqualInput.upper] using hYa j.succ
  have hsep (i ω t) (ht : t ≤ d.horizon) : d.Y i ω t < d.upper i ω t := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [CompactEqualInput.upper] using (d.inside (Fin.last n) ω t ht).2
    · simpa [CompactEqualInput.upper] using d.ordered ω t ht j.castSucc_lt_succ
  have hinitU (i ω) : d.initial i ω ≤ d.upper i ω 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [CompactEqualInput.upper] using (d.initial_domain (Fin.last n) ω).2
    · simpa [CompactEqualInput.upper] using
        (d.initial_interlaces ω).2 j.castSucc j.succ (by simp)
  have hdomain (i ω t) (ht : t ≤ d.horizon) :
      d.a ≤ d.Y i ω t ∧ d.upper i ω t ≤ d.c := by
    refine ⟨(d.inside i ω t ht).1.le, ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [CompactEqualInput.upper]
    · simpa [CompactEqualInput.upper] using (d.inside j.succ ω t ht).2.le
  obtain ⟨S⟩ := exists_compact_coordinate_prefix_family B hB ℱ hBa hind hnull
    b σ d.a d.c d.endpoint_separated.le Lb hbL hσ hρ K hnoise d.initial hξa
    d.Y d.upper hYa hua d.horizon hsep
    (fun i ω => (d.initial_interlaces ω).1 i) hinitU hdomain
  refine ⟨S, ?_⟩
  intro ω t ht
  constructor
  · intro i
    simpa only [min_eq_left ht] using (S.bounds i ω t).1
  · intro i j hij
    have hi : i.val < n := by have hj := j.isLt; omega
    let k : Fin n := ⟨i.val, hi⟩
    have hik : i = k.castSucc := Fin.ext rfl
    have hjk : j = k.succ := Fin.ext (by dsimp [k]; omega)
    rw [hik, hjk]
    simpa only [min_eq_left ht, CompactEqualInput.upper, Fin.snoc_castSucc]
      using (S.bounds k.castSucc ω t).2

/-- Actual greater-Y supplied-level compact prefix. Every X coordinate has
its two adjacent Y walls; this asserts no physical-endpoint condition on Y. -/
theorem exists_compact_greaterY_interlacing_prefix {n Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (d : CompactGreaterYInput n Ω)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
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
    ∃ S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b d.a d.c d.horizon
      d.lower d.upper d.initial,
      ∀ ω t, t ≤ d.horizon →
        greaterYInterlaces (fun i => (S.equation i).path t ω) (fun j => d.Y j ω t) := by
  obtain ⟨S⟩ := exists_compact_coordinate_prefix_family B hB ℱ hBa hind hnull
    b σ d.a d.c d.endpoint_separated.le Lb hbL hσ hρ K hnoise d.initial hξa
    d.lower d.upper (fun i => hYa i.castSucc) (fun i => hYa i.succ)
    d.horizon (fun i ω t ht => d.ordered ω t ht i.castSucc_lt_succ)
    (fun i ω => (d.initial_interlaces ω i).1)
    (fun i ω => (d.initial_interlaces ω i).2)
    (fun i ω t ht => ⟨(d.inside i.castSucc ω t ht).1.le, (d.inside i.succ ω t ht).2.le⟩)
  refine ⟨S, ?_⟩
  intro ω t ht i
  simpa only [min_eq_left ht, CompactGreaterYInput.lower, CompactGreaterYInput.upper]
    using S.bounds i ω t

section FamilyConsequences
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {a c : ℝ} {T : ℝ≥0}
  {l u : ι → Ω → C(ℝ≥0, ℝ)} {ξ : ι → Ω → ℝ}

/-- All actual push paths are continuous, start at zero, and charge only
contacts with their actual frozen walls, for every sample. -/
theorem CompactCoordinatePrefixFamily.actual_push_geometry
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ) :
    ∀ i ω,
      Continuous ((S.equation i).lowerPush ω) ∧
      Continuous ((S.equation i).upperPush ω) ∧
      (S.equation i).lowerPush ω 0 = 0 ∧ (S.equation i).upperPush ω 0 = 0 ∧
      (∀ᵐ t ∂((S.equation i).lowerPush ω).measure,
        (S.equation i).path t ω = l i ω (min t T)) ∧
      (∀ᵐ t ∂((S.equation i).upperPush ω).measure,
        (S.equation i).path t ω = u i ω (min t T)) := by
  intro i ω
  rw [S.path_eq i, S.lower_eq i, S.upper_eq i]
  let A := Reflection.globalSolution (S.data i ω)
  refine ⟨A.continuous_lower, A.continuous_upper, A.lower_zero, A.upper_zero, ?_, ?_⟩
  · have h := A.ae_lower_contact
    change ∀ᵐ t ∂(additiveReflectedLower (S.data i) ω).measure,
      additiveReflectedPath (S.data i) t ω = (S.data i ω).lower t at h
    simpa only [(S.walls i ω).1, Reflection.stoppedContinuous_apply] using h
  · have h := A.ae_upper_contact
    change ∀ᵐ t ∂(additiveReflectedUpper (S.data i) ω).measure,
      additiveReflectedPath (S.data i) t ω = (S.data i ω).upper t at h
    simpa only [(S.walls i ω).2, Reflection.stoppedContinuous_apply] using h

/-- Every original-coefficient canonical equation holds on one common event,
for every coordinate and every time in the closed prefix. -/
theorem CompactCoordinatePrefixFamily.common_prefix_equations
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ) :
    ∀ᵐ ω ∂P, ∀ i, ∀ t, t ≤ T →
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

end FamilyConsequences

end InterlacingDiffusions.Stochastic
