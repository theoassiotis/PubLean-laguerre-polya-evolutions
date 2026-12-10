module

public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Actual killed marginal measures of the constructed interior-lifetime
scalar path, and exact removal of the finite compact/time cutoffs. These are
same-construction law statements, not a transition kernel, Markov semigroup,
weak uniqueness result, or identification with a scalar density. -/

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

/-- The actual scalar marginal killed at the constructed interior lifetime. -/
def killedLaw (t : ℝ≥0) : Measure ℝ :=
  Measure.map (F.path t) (P.restrict {ω | (t : WithTop ℝ≥0) < F.lifetime ω})

theorem survival_measurableSet (t : ℝ≥0) :
    MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < F.lifetime ω} := by
  have h := F.lifetime_isStoppingTime t
  simpa only [compl_ofPred, not_le] using h.compl

theorem killedLaw_mass (t : ℝ≥0) :
    F.killedLaw t univ = P {ω | (t : WithTop ℝ≥0) < F.lifetime ω} := by
  rw [killedLaw, Measure.map_apply ((F.path_adapted t).mono (ℱ.le t)).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

theorem killedLaw_mass_le_one (t : ℝ≥0) : F.killedLaw t univ ≤ 1 := by
  rw [F.killedLaw_mass t]
  exact prob_le_one

/-- The genuine killed law starts from the actual point mass at x. -/
theorem killedLaw_zero : F.killedLaw 0 = Measure.dirac x := by
  have hs : {ω | (0 : WithTop ℝ≥0) < F.lifetime ω} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact F.lifetime_pos ω
  have hp : F.path 0 = fun _ => x := funext F.path_initial
  change Measure.map (F.path 0) (P.restrict {ω | (0 : WithTop ℝ≥0) < F.lifetime ω}) = Measure.dirac x
  rw [hs, Measure.restrict_univ, hp, Measure.map_const, measure_univ, one_smul]

/-- Each actual compact killed law is the restriction of the same glued path
by that actual compact clock, with no replacement of its sample path law. -/
theorem prefix_killedLaw_eq_glued (n : ℕ) (t : ℝ≥0) :
    (F.prefix_data n).killedLaw t =
      Measure.map (F.path t) (P.restrict {ω | t < F.clock n ω}) := by
  apply Measure.map_congr
  have hs : MeasurableSet {ω | t < F.clock n ω} := by
    apply ℱ.le t
    have h := F.clock_isStoppingTime n t
    simpa only [WithTop.coe_le_coe, compl_ofPred, not_le] using h.compl
  apply (ae_restrict_iff' hs).mpr
  filter_upwards [F.path_prefix] with ω he ht
  exact (he n t ht.le).symm

/-- The actual compact killed measures are monotone in the exhaustion index. -/
theorem prefix_killedLaw_monotone (t : ℝ≥0) : Monotone (fun n => (F.prefix_data n).killedLaw t) := by
  intro n m hnm
  dsimp only
  rw [F.prefix_killedLaw_eq_glued n t, F.prefix_killedLaw_eq_glued m t]
  apply Measure.map_mono
  · apply Measure.restrict_mono_ae
    filter_upwards [F.consistency_event] with ω he hn
    exact hn.trans_le (he n m hnm).1
  · exact ((F.path_adapted t).mono (ℱ.le t)).measurable

/-- Exact compact-cutoff removal on every measurable target set, including
all mass lost at the actual interior lifetime. -/
theorem killedLaw_apply_eq_iSup (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    F.killedLaw t A = ⨆ n, (F.prefix_data n).killedLaw t A := by
  let s : ℕ → Set Ω := fun n => (F.path t ⁻¹' A) ∩ {ω | t < F.clock n ω}
  have hpathm : Measurable (F.path t) := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have he : (F.path t ⁻¹' A) ∩ {ω | (t : WithTop ℝ≥0) < F.lifetime ω} = ⋃ n, s n := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, s]
    constructor
    · rintro ⟨ha, ht⟩
      obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
      exact ⟨n, ha, hn⟩
    · rintro ⟨n, ha, ht⟩
      exact ⟨ha, (F.clock_lt_lifetime_coverage ω t).mpr ⟨n, ht⟩⟩
  rw [killedLaw, Measure.map_apply hpathm hA, Measure.restrict_apply (hpathm hA), he,
    measure_iUnion_eq_iSup_accumulate]
  apply iSup_congr
  intro n
  rw [F.prefix_killedLaw_eq_glued n t, Measure.map_apply hpathm hA,
    Measure.restrict_apply (hpathm hA)]
  apply measure_congr
  filter_upwards [F.consistency_event] with ω he
  simp only [mem_accumulate, s, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  apply propext
  constructor
  · rintro ⟨m, hmn, ha, ht⟩
    exact ⟨ha, ht.trans_le (he m n hmn).1⟩
  · rintro ⟨ha, ht⟩
    exact ⟨n, le_rfl, ha, ht⟩

/-- Setwise convergence of the actual compact killed laws to the actual
interior-lifetime killed marginal. No density or semigroup is postulated. -/
theorem prefix_killedLaw_apply_tendsto (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    Tendsto (fun n => (F.prefix_data n).killedLaw t A) atTop (𝓝 (F.killedLaw t A)) := by
  rw [F.killedLaw_apply_eq_iSup t hA]
  exact tendsto_atTop_iSup fun n m hnm => (F.prefix_killedLaw_monotone t hnm) A

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
