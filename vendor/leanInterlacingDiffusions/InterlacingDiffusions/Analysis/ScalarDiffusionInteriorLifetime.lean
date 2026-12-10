module

public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorFamily

/-! An actual adapted interior-lifetime path glued from the constructed scalar
family. The lifetime is the supremum of genuine compact-exit stopping times.
The original SDE is proved on every actual prefix. No endpoint classification,
nonexplosion, Markov law, density, or entrance continuation is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- The actual bounded closed-exit clock at the nth compact interior interval. -/
def clock (n : ℕ) : Ω → ℝ≥0 :=
  scalarInteriorExit (F.prefix_data n).path (E.lower n) (E.upper n) (scalarInteriorHorizon n)

/-- The interior lifetime, allowing finite compact escape or infinite lifetime. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ n, (F.clock n ω : WithTop ℝ≥0)

/-- The actual glued path. Eventual prefix agreement identifies this measurable
limsup with each constructed continuous prefix, throughout that prefix. -/
def path (t : ℝ≥0) (ω : Ω) : ℝ := limsup (fun n => (F.prefix_data n).path t ω) atTop

theorem clock_pos (n : ℕ) (ω : Ω) : 0 < F.clock n ω :=
  (F.prefix_data n).exit_pos (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n) ω

theorem clock_isStoppingTime (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (F.clock n ω : WithTop ℝ≥0)) :=
  (F.prefix_data n).exit_isStoppingTime

/-- Countable suprema preserve the actual stopping-time property here, by the
literal intersection of the measurable lower events. -/
theorem lifetime_isStoppingTime : IsStoppingTime ℱ F.lifetime := by
  intro t
  have he : {ω | F.lifetime ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ n, {ω | (F.clock n ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime, iSup_le_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun n => F.clock_isStoppingTime n t

theorem lifetime_pos (ω : Ω) : (0 : WithTop ℝ≥0) < F.lifetime ω :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (F.clock_pos 0 ω)) (le_iSup (fun n => (F.clock n ω : WithTop ℝ≥0)) 0)

theorem clock_lt_lifetime_coverage (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < F.lifetime ω ↔ ∃ n, t < F.clock n ω := by
  simp only [lifetime, lt_iSup_iff, WithTop.coe_lt_coe]

theorem path_adapted : StronglyAdapted ℱ F.path := by
  intro t
  apply Measurable.stronglyMeasurable
  apply Measurable.limsup
  intro n
  exact ((F.prefix_data n).adapted t).measurable

theorem path_initial (ω : Ω) : F.path 0 ω = x := by
  unfold path
  have he : (fun n => (F.prefix_data n).path 0 ω) = fun _ : ℕ => x :=
    funext fun n => (F.prefix_data n).initial ω
  rw [he, limsup_const]

/-- All pairwise consistency assertions hold simultaneously, including the
monotonicity of the actual compact-exit clocks. -/
theorem consistency_event : ∀ᵐ ω ∂P, ∀ n m, n ≤ m →
    F.clock n ω ≤ F.clock m ω ∧ ∀ t, t ≤ F.clock n ω →
      (F.prefix_data n).path t ω = (F.prefix_data m).path t ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases h : n ≤ m
  · exact (F.consistent n m h).mono fun _ he _ => he
  · exact Eventually.of_forall fun _ hn => False.elim (h hn)

/-- The glued actual path agrees with every constructed source path on its
entire closed prefix, on one event for all indices and times. -/
theorem path_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    F.path t ω = (F.prefix_data n).path t ω := by
  filter_upwards [F.consistency_event] with ω he n t ht
  unfold path
  have hevent : ∀ᶠ m in atTop, (F.prefix_data m).path t ω = (F.prefix_data n).path t ω :=
    eventually_atTop.mpr ⟨n, fun m hnm => ((he n m hnm).2 t ht).symm⟩
  rw [limsup_congr hevent, limsup_const]

theorem path_prefix_continuous : ∀ᵐ ω ∂P, ∀ n,
    ContinuousOn (fun t => F.path t ω) (Iic (F.clock n ω)) := by
  filter_upwards [F.path_prefix] with ω he n
  exact ((F.prefix_data n).continuous_path ω).continuousOn.congr (fun t ht => he n t ht)

/-- The actual glued path remains in I at every time strictly before its
interior lifetime. This does not identify physical endpoint behavior. -/
theorem path_mem_before_lifetime : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < F.lifetime ω → F.path t ω ∈ I := by
  filter_upwards [F.path_prefix] with ω he t ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  rw [he n t hn.le]
  exact E.inside n ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
    (E.lower_initial n) (E.upper_initial n) ω hn.le)

/-- The actual glued path is continuous at every time strictly before its
interior lifetime, on one event for all such times. -/
theorem path_continuousAt_before_lifetime : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < F.lifetime ω → ContinuousAt (fun s => F.path s ω) t := by
  filter_upwards [F.path_prefix] with ω he t ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  have hevent : (fun s => F.path s ω) =ᶠ[𝓝 t] (fun s => (F.prefix_data n).path s ω) := by
    filter_upwards [isOpen_Iio.mem_nhds hn] with s hs
    exact he n s hs.le
  exact ((F.prefix_data n).continuous_path ω).continuousAt.congr_of_eventuallyEq hevent

/-- If the interior lifetime is finite, every sufficiently late compact clock
hits its actual spatial boundary: the growing artificial time caps have
already exceeded the lifetime. No physical endpoint classification is made. -/
theorem finite_lifetime_spatial_exit : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω = (L : WithTop ℝ≥0) → ∀ n, L < scalarInteriorHorizon n →
      F.path (F.clock n ω) ω = E.lower n ∨ F.path (F.clock n ω) ω = E.upper n := by
  filter_upwards [F.path_prefix] with ω he L hL n hn
  have hclock : F.clock n ω ≤ L := by
    apply WithTop.coe_le_coe.mp
    exact (le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n).trans_eq hL
  have htouch := boundedClosedExitTime_touch
    (scalarInteriorSensor (F.prefix_data n).path (E.lower n) (E.upper n))
    (scalarInteriorHorizon n) ω
    (scalarInteriorSensor_continuous _ _ _ ω ((F.prefix_data n).continuous_path ω))
    (hclock.trans_lt hn)
  have hb := (F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
    (E.lower_initial n) (E.upper_initial n) ω (t := F.clock n ω) le_rfl
  rw [he n _ le_rfl]
  change min ((F.prefix_data n).path (F.clock n ω) ω-E.lower n)
    (E.upper n-(F.prefix_data n).path (F.clock n ω) ω) ≤ 0 at htouch
  rcases min_le_iff.mp htouch with hl | hu
  · exact Or.inl (le_antisymm (by linarith) hb.1)
  · exact Or.inr (le_antisymm hb.2 (by linarith))

/-- The original-coefficient SDE on every actual interior prefix. Each
Brownian integral is the already constructed true integral of that prefix's
explicit continuation, with its actual terminal characterization. -/
theorem original_equation_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    F.path t ω = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (F.path r.toNNReal ω)) +
      (F.prefix_data n).integral t ω := by
  have heq := ae_all_iff.mpr fun n => (F.prefix_data n).original_equation
  filter_upwards [F.path_prefix, heq] with ω hp he n t ht
  calc
    F.path t ω = (F.prefix_data n).path t ω := hp n t ht
    _ = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), b ((F.prefix_data n).path r.toNNReal ω)) +
        (F.prefix_data n).integral t ω := he n t ht
    _ = _ := by
      congr 2
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact congrArg b (hp n r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)).symm

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
