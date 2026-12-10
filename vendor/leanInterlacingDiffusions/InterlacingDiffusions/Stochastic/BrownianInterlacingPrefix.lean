module
public import InterlacingDiffusions.Stochastic.StoppedInterlacingWalls
public import InterlacingDiffusions.Stochastic.StoppedRegulatorData
public import InterlacingDiffusions.Reflection.Interlacing
public import InterlacingDiffusions.Reflection.OneWallAdapted
public import InterlacingDiffusions.Stochastic.TimeDependentItoFiniteVariationLocal
import Mathlib.Tactic
/-! Actual Brownian additive reflection data on a stopped live interlacing prefix.
All drivers are assumed continuous at every sample. The actual globally separated
stopped lower level constructs the two-wall inputs; exterior coordinates use the
actual one-wall maps. Only the constructed top regulators are frozen at the gap
clock, while all Brownian inputs and the original lower level keep running.
No killed transition law, Markov property or collision-time extension is asserted. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

structure UnequalGlobalInput (n : ℕ) (Ω : Type*) where
  input : Fin (n + 2) → Ω → C(ℝ≥0, ℝ)
  walls : Fin (n + 1) → Ω → C(ℝ≥0, ℝ)
  ordered : ∀ ω t, StrictMono (fun j => walls j ω t)
  initial : ∀ ω, unequalInterlaces (fun i => input i ω 0) (fun j => walls j ω 0)

def unequalFirst {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (ω : Ω) :=
  Reflection.upperWallSolution (d.input 0 ω) (d.walls 0 ω)
    (by simpa [lower] using (d.initial ω 0).1)

def unequalInteriorData {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (i : Fin n) (ω : Ω) : Reflection.GlobalData :=
  ⟨(d.input i.succ.castSucc ω, (d.walls i.castSucc ω, d.walls i.succ ω)),
    (fun t => d.ordered ω t i.castSucc_lt_succ),
    (by simpa [upper] using (d.initial ω i.castSucc).2),
    (by simpa [lower] using (d.initial ω i.succ).1)⟩

def unequalInterior {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (i : Fin n) (ω : Ω) :=
  Reflection.globalSolution (unequalInteriorData d i ω)

def unequalLast {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (ω : Ω) :=
  Reflection.lowerWallSolution (d.input (Fin.last (n + 1)) ω) (d.walls (Fin.last n) ω)
    (by simpa [upper] using (d.initial ω (Fin.last n)).2)

/-- Explicit exterior one-wall and interior global two-wall constructions. -/
def unequalRawCoordinate {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω)
    (j : Fin (n + 2)) (ω : Ω) : C(ℝ≥0, ℝ) × (StieltjesFunction ℝ≥0 × StieltjesFunction ℝ≥0) :=
  (Fin.cons ((unequalFirst d ω).path, 0, (unequalFirst d ω).push)
    (Fin.snoc (fun i : Fin n => ((unequalInterior d i ω).path,
      (unequalInterior d i ω).lowerPush, (unequalInterior d i ω).upperPush))
      ((unequalLast d ω).path, (unequalLast d ω).push, 0)) :
        Fin (n + 2) → C(ℝ≥0, ℝ) × (StieltjesFunction ℝ≥0 × StieltjesFunction ℝ≥0)) j

def unequalRawPath {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (j : Fin (n + 2)) (ω : Ω) :=
  (unequalRawCoordinate d j ω).1

def unequalRawLower {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (j : Fin (n + 2)) (ω : Ω) :=
  (unequalRawCoordinate d j ω).2.1

def unequalRawUpper {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (j : Fin (n + 2)) (ω : Ω) :=
  (unequalRawCoordinate d j ω).2.2

def unequalStoppedLower {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (ρ : Ω → ℝ≥0)
    (j : Fin (n + 2)) (ω : Ω) := Reflection.stoppedStieltjes (unequalRawLower d j ω) (ρ ω)

def unequalStoppedUpper {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (ρ : Ω → ℝ≥0)
    (j : Fin (n + 2)) (ω : Ω) := Reflection.stoppedStieltjes (unequalRawUpper d j ω) (ρ ω)

def unequalContinuation {n : ℕ} {Ω : Type*} (d : UnequalGlobalInput n Ω) (ρ : Ω → ℝ≥0) :
    ℝ≥0 → Ω → Fin (n + 2) → ℝ :=
  fun t ω i => d.input i ω t + unequalStoppedLower d ρ i ω t - unequalStoppedUpper d ρ i ω t

abbrev BrownianPrefixCoordinate (n : ℕ) := Fin (n + 2) ⊕ Fin (n + 1)

def brownianOffset {Ω ι : Type*} (v : ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ι → ℝ :=
  fun t ω i => v i + B i t ω - B i 0 ω

def brownianPrefixBottom {Ω : Type*} {n : ℕ} (y : Fin (n + 1) → ℝ)
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ) :=
  brownianOffset y (fun j => B (Sum.inr j))

def brownianPrefixExit {Ω : Type*} {n : ℕ} (δ : ℝ) (y : Fin (n + 1) → ℝ)
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :=
  interlacingGapExit δ (brownianPrefixBottom y B) T

def brownianPrefixInput {Ω : Type*} {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (x : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ) (hxy : unequalInterlaces x y)
    (hgap : ∀ i : Fin n, 2 * δ ≤ y i.succ - y i.castSucc)
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => B i t ω)) (T : ℝ≥0) : UnequalGlobalInput n Ω where
  input i ω := ⟨fun t => x i + B (Sum.inl i) t ω - B (Sum.inl i) 0 ω,
    (continuous_const.add (hc (Sum.inl i) ω)).sub continuous_const⟩
  walls j ω := ⟨fun t => stoppedInterlacingWalls δ (brownianPrefixBottom y B) T t ω j,
    (continuous_apply j).comp (((continuous_pi (fun k =>
      (continuous_const.add (hc (Sum.inr k) ω)).sub continuous_const))).comp
        (continuous_id.min continuous_const))⟩
  ordered ω t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply sub_pos.mp
    apply lt_of_lt_of_le hδ
    apply interlacingGapExit_gaps δ hδ (brownianPrefixBottom y B)
      (fun ω => continuous_pi fun j => (continuous_const.add (hc (Sum.inr j) ω)).sub continuous_const)
      (fun ω i => by simpa [brownianPrefixBottom, brownianOffset] using hgap i) T ω
      (min t (brownianPrefixExit δ y B T ω)) (min_le_right _ _) i
  initial ω := by
    simpa [stoppedInterlacingWalls, brownianPrefixBottom, brownianOffset] using hxy

def brownianPrefixState {Ω : Type*} {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (x : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ) (hxy : unequalInterlaces x y)
    (hgap : ∀ i : Fin n, 2 * δ ≤ y i.succ - y i.castSucc)
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => B i t ω)) (T : ℝ≥0) :
    ℝ≥0 → Ω → BrownianPrefixCoordinate n → ℝ :=
  fun t ω => Sum.elim
    (unequalContinuation (brownianPrefixInput δ hδ x y hxy hgap B hc T) (brownianPrefixExit δ y B T) t ω)
    (brownianPrefixBottom y B t ω)

def brownianPrefixLower {Ω : Type*} {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (x : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ) (hxy : unequalInterlaces x y)
    (hgap : ∀ i : Fin n, 2 * δ ≤ y i.succ - y i.castSucc)
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => B i t ω)) (T : ℝ≥0) :
    BrownianPrefixCoordinate n → Ω → StieltjesFunction ℝ≥0 :=
  Sum.elim (unequalStoppedLower (brownianPrefixInput δ hδ x y hxy hgap B hc T) (brownianPrefixExit δ y B T))
    (fun _ _ => 0)

def brownianPrefixUpper {Ω : Type*} {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (x : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ) (hxy : unequalInterlaces x y)
    (hgap : ∀ i : Fin n, 2 * δ ≤ y i.succ - y i.castSucc)
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => B i t ω)) (T : ℝ≥0) :
    BrownianPrefixCoordinate n → Ω → StieltjesFunction ℝ≥0 :=
  Sum.elim (unequalStoppedUpper (brownianPrefixInput δ hδ x y hxy hgap B hc T) (brownianPrefixExit δ y B T))
    (fun _ _ => 0)


theorem unequalRaw_geometry {Ω : Type*} {n : ℕ} (d : UnequalGlobalInput n Ω) :
    (∀ i ω, Continuous (unequalRawLower d i ω)) ∧
    (∀ i ω, Continuous (unequalRawUpper d i ω)) ∧
    (∀ i ω, unequalRawLower d i ω 0 = 0) ∧
    (∀ i ω, unequalRawUpper d i ω 0 = 0) ∧
    (∀ i ω t, unequalRawPath d i ω t = d.input i ω t + unequalRawLower d i ω t - unequalRawUpper d i ω t) ∧
    (∀ i ω, ∀ᵐ t ∂(unequalRawLower d i ω).measure,
      ∃ j, unequalRawPath d i ω t = d.walls j ω t) ∧
    (∀ i ω, ∀ᵐ t ∂(unequalRawUpper d i ω).measure,
      ∃ j, unequalRawPath d i ω t = d.walls j ω t) ∧
    ∀ ω t, unequalInterlaces (fun i => unequalRawPath d i ω t) (fun j => d.walls j ω t) := by
  have hi (i : Fin (n + 2)) (ω : Ω) :
      Continuous (unequalRawLower d i ω) ∧ Continuous (unequalRawUpper d i ω) ∧
      unequalRawLower d i ω 0 = 0 ∧ unequalRawUpper d i ω 0 = 0 ∧
      (∀ t, unequalRawPath d i ω t = d.input i ω t + unequalRawLower d i ω t - unequalRawUpper d i ω t) ∧
      (∀ᵐ t ∂(unequalRawLower d i ω).measure, ∃ j, unequalRawPath d i ω t = d.walls j ω t) ∧
      (∀ᵐ t ∂(unequalRawUpper d i ω).measure, ∃ j, unequalRawPath d i ω t = d.walls j ω t) := by
    refine Fin.cases ?_ (fun k => Fin.lastCases ?_ (fun j => ?_) k) i
    · let S := unequalFirst d ω
      change Continuous (0 : StieltjesFunction ℝ≥0) ∧ Continuous S.push ∧
        (0 : StieltjesFunction ℝ≥0) 0 = 0 ∧ S.push 0 = 0 ∧
        (∀ t, S.path t = d.input 0 ω t + (0 : StieltjesFunction ℝ≥0) t - S.push t) ∧
        (∀ᵐ t ∂(0 : StieltjesFunction ℝ≥0).measure, ∃ j, S.path t = d.walls j ω t) ∧
        (∀ᵐ t ∂S.push.measure, ∃ j, S.path t = d.walls j ω t)
      refine ⟨continuous_const, S.continuous_push, rfl, S.push_zero, ?_, ?_, ?_⟩
      · intro t
        simpa only [StieltjesFunction.zero_apply, add_zero] using S.decomposition t
      · simp only [StieltjesFunction.measure_zero, ae_zero, Filter.eventually_bot]
      · exact (Reflection.ae_contact_of_noncontact_null _ S.path (d.walls 0 ω)
          S.upper_bound S.contact).mono (fun t ht => ⟨0, ht⟩)
    · simp only [unequalRawLower, unequalRawUpper, unequalRawPath, unequalRawCoordinate,
        Fin.cons_succ, Fin.snoc_last]
      let S := unequalLast d ω
      change Continuous S.push ∧ Continuous (0 : StieltjesFunction ℝ≥0) ∧
        S.push 0 = 0 ∧ (0 : StieltjesFunction ℝ≥0) 0 = 0 ∧
        (∀ t, S.path t = d.input (Fin.last (n + 1)) ω t + S.push t - (0 : StieltjesFunction ℝ≥0) t) ∧
        (∀ᵐ t ∂S.push.measure, ∃ j, S.path t = d.walls j ω t) ∧
        (∀ᵐ t ∂(0 : StieltjesFunction ℝ≥0).measure, ∃ j, S.path t = d.walls j ω t)
      refine ⟨S.continuous_push, continuous_const, S.push_zero, rfl, ?_, ?_, ?_⟩
      · intro t
        simpa only [StieltjesFunction.zero_apply, sub_zero] using S.decomposition t
      · exact (Reflection.ae_contact_of_noncontact_null _ (d.walls (Fin.last n) ω) S.path
          S.lower_bound S.contact).mono (fun t ht => ⟨Fin.last n, ht.symm⟩)
      · simp only [StieltjesFunction.measure_zero, ae_zero, Filter.eventually_bot]
    · simp only [unequalRawLower, unequalRawUpper, unequalRawPath, unequalRawCoordinate,
        Fin.cons_succ, Fin.snoc_castSucc]
      let S := unequalInterior d j ω
      change Continuous S.lowerPush ∧ Continuous S.upperPush ∧
        S.lowerPush 0 = 0 ∧ S.upperPush 0 = 0 ∧
        (∀ t, S.path t = d.input j.castSucc.succ ω t + S.lowerPush t - S.upperPush t) ∧
        (∀ᵐ t ∂S.lowerPush.measure, ∃ k, S.path t = d.walls k ω t) ∧
        (∀ᵐ t ∂S.upperPush.measure, ∃ k, S.path t = d.walls k ω t)
      exact ⟨S.continuous_lower, S.continuous_upper, S.lower_zero, S.upper_zero,
        S.decomposition, S.ae_lower_contact.mono (fun t ht => ⟨j.castSucc, ht⟩),
        S.ae_upper_contact.mono (fun t ht => ⟨j.succ, ht⟩)⟩
  refine ⟨fun i ω => (hi i ω).1, fun i ω => (hi i ω).2.1,
    fun i ω => (hi i ω).2.2.1, fun i ω => (hi i ω).2.2.2.1,
    fun i ω => (hi i ω).2.2.2.2.1, fun i ω => (hi i ω).2.2.2.2.2.1,
    fun i ω => (hi i ω).2.2.2.2.2.2, ?_⟩
  intro ω t i
  constructor
  · change unequalRawPath d i.castSucc ω t ≤ d.walls i ω t
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (unequalFirst d ω).upper_bound t
    · simpa [unequalRawPath, unequalRawCoordinate, unequalInteriorData, Reflection.GlobalData.lower, Reflection.GlobalData.upper] using
        (unequalInterior d j ω).upper_bound t
  · change d.walls i ω t ≤ unequalRawPath d i.succ ω t
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [unequalRawPath, unequalRawCoordinate] using (unequalLast d ω).lower_bound t
    · simpa [unequalRawPath, unequalRawCoordinate, unequalInteriorData, Reflection.GlobalData.lower, Reflection.GlobalData.upper] using
        (unequalInterior d j ω).lower_bound t

theorem unequalRaw_net_stronglyAdapted {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (d : UnequalGlobalInput n Ω)
    (hz : ∀ i, Adapted ℱ (fun t ω => d.input i ω t))
    (hv : ∀ j, Adapted ℱ (fun t ω => d.walls j ω t)) :
    ∀ i, StronglyAdapted ℱ (fun t ω => unequalRawLower d i ω t - unequalRawUpper d i ω t) := by
  intro i
  refine Fin.cases ?_ (fun k => Fin.lastCases ?_ (fun j => ?_) k) i
  · have h := Reflection.stronglyAdapted_upperRegulator ℱ (d.input 0) (d.walls 0) (hz 0) (hv 0)
    have hn : StronglyAdapted ℱ (fun t ω => -Reflection.upperRegulator (d.input 0 ω) (d.walls 0 ω) t) := by
      intro t
      convert (h t).neg using 1
    simpa [unequalRawLower, unequalRawUpper, unequalRawCoordinate, unequalFirst,
      Reflection.upperWallSolution, Reflection.upperRegulator, Reflection.lowerRegulatorStieltjes] using hn
  · have h := Reflection.stronglyAdapted_lowerRegulator ℱ (d.input (Fin.last (n + 1)))
      (d.walls (Fin.last n)) (hz _) (hv _)
    simpa [unequalRawLower, unequalRawUpper, unequalRawCoordinate, unequalLast,
      Reflection.lowerWallSolution, Reflection.lowerRegulatorStieltjes] using h
  · have h := (Reflection.adapted_globalRegulatorNet ℱ (fun ω => unequalInteriorData d j ω)
      (hz j.castSucc.succ) (hv j.castSucc) (hv j.succ)).stronglyAdapted
    simpa [unequalRawLower, unequalRawUpper, unequalRawCoordinate, unequalInterior] using h

theorem canonical_unit_local_brownian_increment {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hc : ∀ ω, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, ∀ T, continuousLocalIto hB ℱ hBa hind
      (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
      (Filter.Eventually.of_forall (fun _ => continuous_const)) T ω = B T ω - B 0 ω := by
  have h := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
    (Filter.Eventually.of_forall (fun _ => continuous_const))
    (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
    (Filter.Eventually.of_forall (fun _ => continuous_const)) 1
    (Filter.Eventually.of_forall (fun _ _ => by simp))
    (fun t ω => B t ω - B 0 ω)
    (Filter.Eventually.of_forall (fun ω => (hc ω).sub continuous_const))
    (fun T => canonical_brownian_increment hB.toIsPreBrownianReal ℱ hBa hind T)
  filter_upwards [h] with ω hω
  intro T
  exact hω T (fun _ _ => rfl) T le_rfl

private theorem brownianOffset_stronglyAdapted {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (v : ι → ℝ)
    (B : ι → ℝ≥0 → Ω → ℝ) (ha : ∀ i, StronglyAdapted ℱ (B i)) :
    StronglyAdapted ℱ (brownianOffset v B) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (measurable_const.fun_add (ha i t).measurable).fun_sub
      (((ha i 0).mono (ℱ.mono zero_le)).measurable)).stronglyMeasurable

set_option linter.unusedVariables false in
theorem brownianInterlacingPrefix_itoData {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (hc : ∀ i ω, Continuous (fun t => B i t ω))
    (δ : ℝ) (hδ : 0 < δ) (x : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ)
    (hxy : unequalInterlaces x y) (hgap : ∀ i : Fin n, 2 * δ ≤ y i.succ - y i.castSucc) (T : ℝ≥0) :
    let W := brownianPrefixState δ hδ x y hxy hgap B hc T
    let kL := brownianPrefixLower δ hδ x y hxy hgap B hc T
    let kU := brownianPrefixUpper δ hδ x y hxy hgap B hc T
    IsStoppingTime ℱ (fun ω => (brownianPrefixExit δ y B T ω : WithTop ℝ≥0)) ∧
    StronglyAdapted ℱ W ∧ (∀ ω, Continuous (fun t => W t ω)) ∧
    (∀ i ω, Continuous (kL i ω)) ∧ (∀ i ω, Continuous (kU i ω)) ∧
    (∀ i ω, kL i ω 0 = 0) ∧ (∀ i ω, kU i ω 0 = 0) ∧
    (∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t)) ∧
    (∀ i S, (fun ω => W S ω i - W 0 ω i - (kL i ω S - kU i ω S)) =ᵐ[P]
      continuousLocalIto (hB i) ℱ (hBa i) (hind i)
        (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
        (Filter.Eventually.of_forall (fun _ => continuous_const)) S) ∧
    (∀ i : Fin (n + 2), ∀ ω, ∀ᵐ t ∂(kL (Sum.inl i) ω).measure,
      ∃ j : Fin (n + 1), W t ω (Sum.inl i) = W t ω (Sum.inr j)) ∧
    (∀ i : Fin (n + 2), ∀ ω, ∀ᵐ t ∂(kU (Sum.inl i) ω).measure,
      ∃ j : Fin (n + 1), W t ω (Sum.inl i) = W t ω (Sum.inr j)) ∧
    (∀ j : Fin (n + 1), ∀ ω, (kL (Sum.inr j) ω).measure = 0) ∧
    (∀ j : Fin (n + 1), ∀ ω, (kU (Sum.inr j) ω).measure = 0) ∧
    (∀ ω, (∀ i, W 0 ω (Sum.inl i) = x i) ∧ (∀ j, W 0 ω (Sum.inr j) = y j)) ∧
    (∀ ω t, t ≤ brownianPrefixExit δ y B T ω →
      unequalInterlaces (fun i => W t ω (Sum.inl i)) (fun j => W t ω (Sum.inr j))) ∧
    ∀ ω t, t ≤ brownianPrefixExit δ y B T ω → ∀ i,
      W t ω (Sum.inl i) = unequalRawPath (brownianPrefixInput δ hδ x y hxy hgap B hc T) i ω t := by
  classical
  let Y := brownianPrefixBottom y B
  let ρ := brownianPrefixExit δ y B T
  let d := brownianPrefixInput δ hδ x y hxy hgap B hc T
  let W := brownianPrefixState δ hδ x y hxy hgap B hc T
  let kL := brownianPrefixLower δ hδ x y hxy hgap B hc T
  let kU := brownianPrefixUpper δ hδ x y hxy hgap B hc T
  have hYa : StronglyAdapted ℱ Y := brownianOffset_stronglyAdapted ℱ y
    (fun j => B (Sum.inr j)) (fun j => hBa (Sum.inr j))
  have hZa : StronglyAdapted ℱ (brownianOffset x (fun i => B (Sum.inl i))) :=
    brownianOffset_stronglyAdapted ℱ x (fun i => B (Sum.inl i)) (fun i => hBa (Sum.inl i))
  have hYc (ω) : Continuous (fun t => Y t ω) :=
    continuous_pi fun j => (continuous_const.add (hc (Sum.inr j) ω)).sub continuous_const
  have hinit : ∀ ω (i : Fin n), 2 * δ ≤ Y 0 ω i.succ - Y 0 ω i.castSucc := by
    intro ω i
    simpa [Y, brownianPrefixBottom, brownianOffset] using hgap i
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) :=
    interlacingGapExit_isStoppingTime ℱ δ Y hYa hYc T
  have hV := stoppedInterlacingWalls_properties ℱ δ hδ Y hYa hYc hinit T
  have hz (i) : Adapted ℱ (fun t ω => d.input i ω t) := fun t =>
    ((continuous_apply i).comp_stronglyMeasurable (hZa t)).measurable
  have hv (j) : Adapted ℱ (fun t ω => d.walls j ω t) := fun t =>
    ((continuous_apply j).comp_stronglyMeasurable (hV.2.1 t)).measurable
  obtain ⟨hlc, huc, hl0, hu0, hdec, hcl, hcu, hinter⟩ := unequalRaw_geometry d
  have hRa := unequalRaw_net_stronglyAdapted ℱ d hz hv
  have hslc (i ω) : Continuous (unequalStoppedLower d ρ i ω) :=
    Reflection.continuous_stoppedStieltjes _ (hlc i ω) _
  have hsuc (i ω) : Continuous (unequalStoppedUpper d ρ i ω) :=
    Reflection.continuous_stoppedStieltjes _ (huc i ω) _
  have hsl0 (i ω) : unequalStoppedLower d ρ i ω 0 = 0 := by
    simpa [unequalStoppedLower] using hl0 i ω
  have hsu0 (i ω) : unequalStoppedUpper d ρ i ω 0 = 0 := by
    simpa [unequalStoppedUpper] using hu0 i ω
  have hRsa (i) : StronglyAdapted ℱ (fun t ω => unequalStoppedLower d ρ i ω t - unequalStoppedUpper d ρ i ω t) := by
    have hrc (ω) : Continuous (fun t => unequalRawLower d i ω t - unequalRawUpper d i ω t) :=
      (hlc i ω).sub (huc i ω)
    have heq : stoppedProcess (fun t ω => unequalRawLower d i ω t - unequalRawUpper d i ω t)
        (fun ω => (ρ ω : WithTop ℝ≥0)) =
        (fun t ω => unequalStoppedLower d ρ i ω t - unequalStoppedUpper d ρ i ω t) := by
      funext t ω
      simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe,
        unequalStoppedLower, unequalStoppedUpper, Reflection.stoppedStieltjes_apply]
    have h := (hRa i).stoppedProcess hrc hρ
    rw [heq] at h
    exact h
  have hXa (i) : StronglyAdapted ℱ (fun t ω => unequalContinuation d ρ t ω i) := by
    have heq : (fun t ω => unequalContinuation d ρ t ω i) =
        (fun t ω => d.input i ω t + (unequalStoppedLower d ρ i ω t - unequalStoppedUpper d ρ i ω t)) := by
      funext t ω
      dsimp only [unequalContinuation]
      ring
    rw [heq]
    exact (hz i).stronglyAdapted.add (hRsa i)
  have hWa : StronglyAdapted ℱ W := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => by
      cases i with
      | inl i => exact (hXa i t).measurable
      | inr j => exact ((continuous_apply j).comp_stronglyMeasurable (hYa t)).measurable).stronglyMeasurable
  have hWc (ω) : Continuous (fun t => W t ω) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact ((d.input i ω).continuous.add (hslc i ω)).sub (hsuc i ω)
    | inr j => exact (continuous_apply j).comp (hYc ω)
  have hprefix (ω t) (ht : t ≤ ρ ω) (i) : unequalContinuation d ρ t ω i = unequalRawPath d i ω t := by
    change d.input i ω t + unequalRawLower d i ω (min t (ρ ω)) -
      unequalRawUpper d i ω (min t (ρ ω)) = _
    rw [min_eq_left ht]
    exact (hdec i ω t).symm
  have hwall (ω t) (ht : t ≤ ρ ω) (j) : d.walls j ω t = Y t ω j := by
    change Y (min t (ρ ω)) ω j = Y t ω j
    rw [min_eq_left ht]
  have hres (i S ω) : W S ω i - W 0 ω i - (kL i ω S - kU i ω S) = B i S ω - B i 0 ω := by
    cases i with
    | inl i =>
      change (d.input i ω S + unequalStoppedLower d ρ i ω S - unequalStoppedUpper d ρ i ω S) -
        (d.input i ω 0 + unequalStoppedLower d ρ i ω 0 - unequalStoppedUpper d ρ i ω 0) -
        (unequalStoppedLower d ρ i ω S - unequalStoppedUpper d ρ i ω S) = _
      rw [hsl0, hsu0]
      change (x i + B (Sum.inl i) S ω - B (Sum.inl i) 0 ω + _ - _) -
        (x i + B (Sum.inl i) 0 ω - B (Sum.inl i) 0 ω + 0 - 0) - (_ - _) = _
      ring
    | inr j =>
      change (y j + B (Sum.inr j) S ω - B (Sum.inr j) 0 ω) -
        (y j + B (Sum.inr j) 0 ω - B (Sum.inr j) 0 ω) - (0 - 0) = _
      ring
  refine ⟨hρ, hWa, hWc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ω
    cases i with
    | inl i => exact hslc i ω
    | inr j => exact continuous_const
  · intro i ω
    cases i with
    | inl i => exact hsuc i ω
    | inr j => exact continuous_const
  · intro i ω
    cases i with
    | inl i => exact hsl0 i ω
    | inr j => rfl
  · intro i ω
    cases i with
    | inl i => exact hsu0 i ω
    | inr j => rfl
  · intro i
    cases i with
    | inl i => exact hRsa i
    | inr j =>
      intro t
      change StronglyMeasurable[ℱ t] (fun _ : Ω => (0 : ℝ) - 0)
      exact stronglyMeasurable_const
  · intro i S
    filter_upwards [canonical_unit_local_brownian_increment (hB i) ℱ (hBa i) (hind i) (hc i)] with ω hω
    exact (hres i S ω).trans (hω S).symm
  · intro i ω
    change ∀ᵐ t ∂(unequalStoppedLower d ρ i ω).measure,
      ∃ j : Fin (n + 1), unequalContinuation d ρ t ω i = Y t ω j
    rw [unequalStoppedLower, Reflection.stoppedStieltjes_measure]
    apply (ae_restrict_iff' measurableSet_Iic).mpr
    filter_upwards [hcl i ω] with t ht htle
    obtain ⟨j, hj⟩ := ht
    exact ⟨j, (hprefix ω t htle i).trans (hj.trans (hwall ω t htle j))⟩
  · intro i ω
    change ∀ᵐ t ∂(unequalStoppedUpper d ρ i ω).measure,
      ∃ j : Fin (n + 1), unequalContinuation d ρ t ω i = Y t ω j
    rw [unequalStoppedUpper, Reflection.stoppedStieltjes_measure]
    apply (ae_restrict_iff' measurableSet_Iic).mpr
    filter_upwards [hcu i ω] with t ht htle
    obtain ⟨j, hj⟩ := ht
    exact ⟨j, (hprefix ω t htle i).trans (hj.trans (hwall ω t htle j))⟩
  · intro j ω
    exact StieltjesFunction.measure_zero
  · intro j ω
    exact StieltjesFunction.measure_zero
  · intro ω
    constructor
    · intro i
      change d.input i ω 0 + unequalStoppedLower d ρ i ω 0 - unequalStoppedUpper d ρ i ω 0 = x i
      rw [hsl0, hsu0]
      change x i + B (Sum.inl i) 0 ω - B (Sum.inl i) 0 ω + 0 - 0 = x i
      ring
    · intro j
      change y j + B (Sum.inr j) 0 ω - B (Sum.inr j) 0 ω = y j
      ring
  · intro ω t ht
    change unequalInterlaces (unequalContinuation d ρ t ω) (Y t ω)
    have hx : unequalContinuation d ρ t ω = fun i => unequalRawPath d i ω t :=
      funext (hprefix ω t ht)
    have hy : (fun j => d.walls j ω t) = Y t ω := funext (hwall ω t ht)
    rw [hx, ← hy]
    exact hinter ω t
  · exact hprefix

end InterlacingDiffusions.Stochastic
