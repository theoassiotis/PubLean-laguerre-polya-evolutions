module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorTests
import Mathlib.Tactic

/-! Actual finite physical-endpoint hitting events and full absorbed paths.
The set of killed endpoints and the post-hit absorption property are supplied;
no endpoint classification or accessibility conclusion is inferred. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology
namespace InterlacingDiffusions

/-- A continuous sensor for hitting one of the explicitly killed endpoints. -/
def physicalEndpointSensor {n : ℕ} (E : Finset ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ e ∈ E, (z i - e)^2

lemma continuous_physicalEndpointSensor {n : ℕ} (E : Finset ℝ) :
    Continuous (@physicalEndpointSensor n E) := by
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro e _
  exact ((continuous_apply i).sub continuous_const).pow 2

lemma physicalEndpointSensor_nonpos_iff {n : ℕ} (E : Finset ℝ) (z : Fin n → ℝ) :
    physicalEndpointSensor E z ≤ 0 ↔ ∃ i e, e ∈ E ∧ z i = e := by
  have hn : 0 ≤ physicalEndpointSensor E z :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun e _ => sq_nonneg _
  have hz : physicalEndpointSensor E z = 0 ↔ ∃ i e, e ∈ E ∧ z i = e := by
    simp only [physicalEndpointSensor,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,
      sq_eq_zero_iff,sub_eq_zero]
  exact ⟨fun h => hz.mp (le_antisymm h hn),fun h => (hz.mpr h).le⟩

/-- Actual hitting of a supplied killed physical endpoint, up to and including T. -/
def physicalEndpointEvent {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (E : Finset ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ∃ s, s ≤ T ∧ ∃ i e, e ∈ E ∧ X s ω i = e}

lemma physicalEndpointEvent_eq_closedPrefixEvent {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (E : Finset ℝ) (T : ℝ≥0)
    (hc : ∀ ω, Continuous (fun s => X s ω)) :
    physicalEndpointEvent X E T = closedPrefixEvent (fun s ω => physicalEndpointSensor E (X s ω)) T := by
  ext ω
  rw [closedPrefixEvent_iff _ T ω ((continuous_physicalEndpointSensor E).comp (hc ω))]
  simp only [physicalEndpointEvent,mem_ofPred_eq,physicalEndpointSensor_nonpos_iff]

lemma measurableSet_physicalEndpointEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (E : Finset ℝ) (T : ℝ≥0) : MeasurableSet[ℱ T] (physicalEndpointEvent X E T) := by
  rw [physicalEndpointEvent_eq_closedPrefixEvent X E T hc]
  exact closedPrefixEvent_measurable ℱ _
    (fun t => (continuous_physicalEndpointSensor E).comp_stronglyMeasurable (hXa t)) T

/-- An actual killed endpoint fixed after it is hit forces an outside-interior
terminal coordinate. Reflecting endpoints are not included in E. -/
lemma terminal_outside_of_physicalEndpointEvent {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (I : Set ℝ) (E : Finset ℝ)
    (hEI : ∀ e ∈ E, e ∉ I) (T : ℝ≥0) (ω : Ω)
    (hfixed : ∀ s i e, e ∈ E → X s ω i = e → ∀ t, s ≤ t → X t ω i = e)
    (hhit : ω ∈ physicalEndpointEvent X E T) : X T ω ∉ scalarInteriorProduct I n := by
  obtain ⟨s,hs,i,e,he,hXe⟩ := hhit
  intro hin
  exact hEI e he (hfixed s i e he hXe T hs ▸ hin i)

/-- The actual terminal law killed at collision and the supplied physical
endpoint hits. It contains no determinant candidate. -/
def physicalEndpointKilledTerminalLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (E : Finset ℝ) (T : ℝ≥0) : Measure (Fin n → ℝ) :=
  (P.restrict ((collisionEvent X T)ᶜ ∩ (physicalEndpointEvent X E T)ᶜ)).map (X T)

end InterlacingDiffusions
