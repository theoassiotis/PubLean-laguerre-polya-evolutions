module

public import InterlacingDiffusions.Stochastic.ScalarOneWallFamily
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! The actual strongly adapted path and single regulator before the
supremum of the nested compact reflecting clocks. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {ξ : Ω → ℝ}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind σ b E ξ)

/-- The actual first artificial hit in the nth chart, with its time cap. -/
def clock (n : ℕ) : Ω → ℝ≥0 :=
  scalarOneWallClock E n (fun t ω => (F.compact n).path ω t)

/-- The actual maximal one-sided lifetime from the compact clocks. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ n, (F.clock n ω : WithTop ℝ≥0)

/-- The actual state before the opposite lifetime. -/
def path : ℝ≥0 → Ω → ℝ :=
  ywLifetimePatch (fun n t ω => (F.compact n).path ω t)

/-- The actual increasing regulator before the opposite lifetime. -/
def push : ℝ≥0 → Ω → ℝ :=
  ywLifetimePatch (fun n t ω => (F.compact n).push ω t)

theorem clock_pos (n : ℕ) (ω : Ω) : 0 < F.clock n ω := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (F.compact n).path ω t
  change 0 < scalarOneWallClock E n X ω
  rw [scalarOneWallClock_eq_closedExit]
  apply boundedClosedExitTime_pos_of_positive_initial _ _ ω
    (halfLineSensor_continuous (!isLower) (E.cutoff n) X ω ((F.compact n).path ω).continuous)
  · have h := F.initial_gap n ω
    cases isLower
    · change 0 < (F.compact n).path ω 0 - E.cutoff n
      rw [(F.compact n).initial]
      exact sub_pos.mpr h
    · change 0 < E.cutoff n - (F.compact n).path ω 0
      rw [(F.compact n).initial]
      exact sub_pos.mpr h
  · exact scalarInteriorHorizon_pos n

theorem clock_le_horizon (n : ℕ) (ω : Ω) : F.clock n ω ≤ scalarInteriorHorizon n := by
  rw [clock, scalarOneWallClock_eq_closedExit]
  exact boundedClosedExitTime_le _ _ _

theorem clock_isStoppingTime (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (F.clock n ω : WithTop ℝ≥0)) :=
  compactScalarOneWallExit_isStoppingTime (F.compact n).adapted
    (fun ω => ((F.compact n).path ω).continuous)
    isLower (E.lower n) (E.upper n) (scalarInteriorHorizon n)

/-- The lifetime is a stopping time of the original filtration. -/
theorem lifetime_isStoppingTime : IsStoppingTime ℱ F.lifetime := by
  intro t
  have he : {ω | F.lifetime ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ n, {ω | (F.clock n ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime, iSup_le_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun n => F.clock_isStoppingTime n t

theorem lifetime_pos (ω : Ω) : (0 : WithTop ℝ≥0) < F.lifetime ω :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (F.clock_pos 0 ω))
    (le_iSup (fun n => (F.clock n ω : WithTop ℝ≥0)) 0)

theorem clock_lt_lifetime_coverage (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < F.lifetime ω ↔ ∃ n, t < F.clock n ω := by
  simp only [lifetime, lt_iSup_iff, WithTop.coe_lt_coe]

theorem path_adapted : StronglyAdapted ℱ F.path :=
  ywLifetimePatch_stronglyAdapted ℱ _ fun n => (F.compact n).adapted

theorem push_adapted : StronglyAdapted ℱ F.push :=
  ywLifetimePatch_stronglyAdapted ℱ _ fun n => (F.compact n).push_adapted

theorem path_initial (ω : Ω) : F.path 0 ω = ξ ω :=
  ywLifetimePatch_const_initial _ ξ (fun n => (F.compact n).initial) ω

theorem push_zero (ω : Ω) : F.push 0 ω = 0 :=
  ywLifetimePatch_const_initial _ (fun _ => 0) (fun n => (F.compact n).push_zero) ω

theorem consistency_event : ∀ᵐ ω ∂P, ∀ n m, n ≤ m →
    F.clock n ω ≤ F.clock m ω ∧ ∀ t, t ≤ F.clock n ω →
      (F.compact n).path ω t = (F.compact m).path ω t ∧
      (F.compact n).push ω t = (F.compact m).push ω t := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases h : n ≤ m
  · exact (F.consistent n m h).mono fun _ he _ => he
  · exact Eventually.of_forall fun _ hn => False.elim (h hn)

/-- One event carries the two glued values on all closed compact prefixes. -/
theorem path_push_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    F.path t ω = (F.compact n).path ω t ∧ F.push t ω = (F.compact n).push ω t := by
  filter_upwards [F.consistency_event] with ω he n t ht
  have hX : ∀ᶠ m in atTop, (F.compact m).path ω t = (F.compact n).path ω t :=
    eventually_atTop.mpr ⟨n, fun m hnm => ((he n m hnm).2 t ht).1.symm⟩
  have hK : ∀ᶠ m in atTop, (F.compact m).push ω t = (F.compact n).push ω t :=
    eventually_atTop.mpr ⟨n, fun m hnm => ((he n m hnm).2 t ht).2.symm⟩
  exact ⟨by dsimp only [path, ywLifetimePatch]; rw [limsup_congr hX, limsup_const],
    by dsimp only [push, ywLifetimePatch]; rw [limsup_congr hK, limsup_const]⟩

theorem path_mem_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    F.path t ω ∈ Icc (E.lower n) (E.upper n) := by
  have hwall := ae_all_iff.mpr fun n => (F.compact n).wall_bound
  filter_upwards [F.path_push_prefix, hwall] with ω hp hw n t ht
  rw [(hp n t ht).1]
  have h0 : (F.compact n).path ω 0 ∈ Icc (E.lower n) (E.upper n) := by
    rw [(F.compact n).initial]
    exact F.initial_mem n ω
  exact compactScalarOneWallExit_prefix_mem isLower (E.lower n) (E.upper n)
    ((F.compact n).path ω).continuous h0 (hw n) ht

/-- Every surviving state belongs to the original interior together with the
one reflecting endpoint. -/
theorem path_mem_before_lifetime : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < F.lifetime ω → F.path t ω ∈ insert wall I := by
  filter_upwards [F.path_mem_prefix] with ω hm t ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  exact E.chart_subset_state n (hm n t hn.le)

theorem path_push_continuousAt_before_lifetime : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < F.lifetime ω →
    ContinuousAt (fun s => F.path s ω) t ∧ ContinuousAt (fun s => F.push s ω) t := by
  filter_upwards [F.path_push_prefix] with ω he t ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  have hX : (fun s => F.path s ω) =ᶠ[𝓝 t] (F.compact n).path ω := by
    filter_upwards [Iio_mem_nhds hn] with s hs
    exact (he n s hs.le).1
  have hK : (fun s => F.push s ω) =ᶠ[𝓝 t] (F.compact n).push ω := by
    filter_upwards [Iio_mem_nhds hn] with s hs
    exact (he n s hs.le).2
  exact ⟨((F.compact n).path ω).continuous.continuousAt.congr_of_eventuallyEq hX,
    ((F.compact n).push_continuous ω).continuousAt.congr_of_eventuallyEq hK⟩

theorem push_monotone_before_lifetime : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
    (t : WithTop ℝ≥0) < F.lifetime ω → F.push s ω ≤ F.push t ω := by
  filter_upwards [F.path_push_prefix] with ω hp s t hst ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  rw [(hp n s (hst.trans hn.le)).2, (hp n t hn.le).2]
  exact ((F.compact n).push ω).mono hst

/-- On every surviving prefix the patched push is an actual normalized
continuous Stieltjes regulator, with support at the physical wall. -/
theorem local_regulator : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    (T : WithTop ℝ≥0) < F.lifetime ω → ∃ k : StieltjesFunction ℝ≥0,
      Continuous k ∧ k 0 = 0 ∧ (∀ t ≤ T, k t = F.push t ω) ∧
      ∀ᵐ t ∂k.measure.restrict (Iic T), F.path t ω = wall := by
  have hc := ae_all_iff.mpr fun n => (F.compact n).contact
  filter_upwards [F.path_push_prefix, hc] with ω hp hcnt T hT
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω T).mp hT
  let k := (F.compact n).push ω
  refine ⟨k, (F.compact n).push_continuous ω, (F.compact n).push_zero ω,
    fun t ht => (hp n t (ht.trans hn.le)).2.symm, ?_⟩
  filter_upwards [ae_restrict_of_ae (hcnt n), ae_restrict_mem measurableSet_Iic] with t hc ht
  rw [(hp n t (ht.trans hn.le)).1, hc, E.physical_wall]

/-- A selected actual canonical equation for each compact prefix. -/
def prefixEquation (n : ℕ) :
    OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower
      (compactScalarOneWall isLower (E.lower n) (E.upper n)) (F.clock n) :=
  Classical.choose ((F.compact n).prefix_equation (scalarInteriorHorizon n))

theorem prefixEquation_path (n : ℕ) :
    (F.prefixEquation n).path = fun t ω => (F.compact n).path ω t :=
  (Classical.choose_spec ((F.compact n).prefix_equation (scalarInteriorHorizon n))).1

theorem prefixEquation_push (n : ℕ) :
    (F.prefixEquation n).push = (F.compact n).push :=
  (Classical.choose_spec ((F.compact n).prefix_equation (scalarInteriorHorizon n))).2

/-- The actual stochastic-integral integrand equals the original state noise
through each cutoff. -/
theorem original_noise_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    (F.prefixEquation n).noise t ω = σ (F.path t ω) := by
  have hn := ae_all_iff.mpr fun n => (F.prefixEquation n).noise_prefix
  filter_upwards [F.path_push_prefix, hn] with ω h hN n t ht
  rw [hN n t ht, F.prefixEquation_path n, (h n t ht).1]

/-- The patched state and push satisfy the original scalar reflected equation
through every actual compact cutoff, using the corresponding canonical Itô
integral. -/
theorem original_equation_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    F.path t ω - ξ ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), b (F.path r.toNNReal ω)) -
      (if isLower then F.push t ω else -F.push t ω) =
    continuousLocalIto hB ℱ hBa hind (F.prefixEquation n).noise
      (F.prefixEquation n).noise_adapted (F.prefixEquation n).noise_continuous t ω := by
  have he := ae_all_iff.mpr fun n => (F.prefixEquation n).original_drift_equation
  filter_upwards [F.path_push_prefix, he] with ω hp hE n t ht
  have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), b (F.path r.toNNReal ω)) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b ((F.compact n).path ω r.toNNReal)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact congrArg b (hp n r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)).1
  have h := hE n t ht
  simp only [F.prefixEquation_path n, F.prefixEquation_push n, (F.compact n).initial] at h
  rw [hDrift, (hp n t ht).1, (hp n t ht).2]
  exact h

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
