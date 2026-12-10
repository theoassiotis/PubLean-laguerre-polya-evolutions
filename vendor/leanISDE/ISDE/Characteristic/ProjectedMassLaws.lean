import ISDE.Characteristic.ExactPositiveTimeMass
import ISDE.ExactEquilibriumLift

/-! Theorem 4.9 and the mass-continuity part of Proposition 4.10.
The total mass at positive times determines the initial trace by
right-continuity of the enhanced path. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE

private noncomputable def positiveTimeNearZero (n : ℕ) : Time := 1 / ((n:Time)+1)

private theorem positiveTimeNearZero_pos (n : ℕ) : 0 < positiveTimeNearZero n := by
  unfold positiveTimeNearZero
  positivity

private theorem tendsto_positiveTimeNearZero : Tendsto positiveTimeNearZero atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A measurable observation of the initial trace made using only the
particle paths at positive times. -/
noncomputable def recoveredInitialTrace (p : Path WPlus) : ℝ :=
  limUnder atTop (fun n => mass (p (positiveTimeNearZero n)))

theorem measurable_recoveredInitialTrace : Measurable recoveredInitialTrace :=
  (StronglyMeasurable.limUnder (fun n =>
    (measurable_mass.comp (ContinuousMap.measurable_eval (positiveTimeNearZero n))).stronglyMeasurable)).measurable

theorem tendsto_projectedMass_at_initialTrace (p : Path OmegaPlus)
    (hp : ∀ t > 0, MassIsExact (p t)) :
    Tendsto (fun n => mass (projectPath p (positiveTimeNearZero n))) atTop
      (𝓝 (gamma (p 0) : ℝ)) := by
  have h := ((enhancedTracePath p).continuous.tendsto 0).comp tendsto_positiveTimeNearZero
  exact h.congr fun n => (hp _ (positiveTimeNearZero_pos n)).symm

theorem recoveredInitialTrace_projectPath (p : Path OmegaPlus)
    (hp : ∀ t > 0, MassIsExact (p t)) :
    recoveredInitialTrace (projectPath p) = (gamma (p 0) : ℝ) :=
  (tendsto_projectedMass_at_initialTrace p hp).limUnder_eq

/-- The right-limit observation recovers the deterministic initial
gamma almost surely under the projected law. -/
theorem ae_recoveredInitialTrace_of_isScalingLimit {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) :
    ∀ᵐ p ∂(projectedLaw (pointLaw Q a)).toMeasure, recoveredInitialTrace p = (gamma a : ℝ) := by
  rw [projectedLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_projectPath.aemeasurable
    (measurableSet_eq_fun measurable_recoveredInitialTrace measurable_const)).mpr
  filter_upwards [ae_exactMass_positive_of_isScalingLimit F Q hScale a ha,ae_pointLaw_initial Q a] with p hp h0
  rw [recoveredInitialTrace_projectPath p hp.2,h0]

/-- Distinct enhanced masses of the same strict initial configuration
give different laws on the original particle paths. -/
theorem theorem4_9 {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a b : OmegaPlus) (ha : IsStrict (particles a)) (hParticle : particles b = particles a)
    (hγ : gamma b ≠ gamma a) :
    projectedLaw (pointLaw Q b) ≠ projectedLaw (pointLaw Q a) := by
  intro he
  have hb : IsStrict (particles b) := hParticle.symm ▸ ha
  have h₁ := ae_recoveredInitialTrace_of_isScalingLimit F Q hScale a ha
  have h₂ := ae_recoveredInitialTrace_of_isScalingLimit F Q hScale b hb
  rw [he] at h₂
  obtain ⟨p,hp₁,hp₂⟩ := (h₁.and h₂).exists
  exact hγ (NNReal.coe_injective (hp₂.symm.trans hp₁))

private theorem projectPath_injOn_sameStart_positiveExact (a : OmegaPlus) :
    InjOn projectPath {p : Path OmegaPlus | p 0 = a ∧ ∀ t > 0, MassIsExact (p t)} := by
  intro p hp q hq he
  apply ContinuousMap.ext
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · exact hp.1.trans hq.1.symm
  · have hpart : particles (p t) = particles (q t) := DFunLike.congr_fun he t
    exact (eq_exactLift_of_massIsExact hpart (hp.2 t ht)).trans
      (eq_exactLift_of_massIsExact rfl (hq.2 t ht)).symm

/-- The total mass is almost surely continuous precisely for the exact
initial enhancement. -/
theorem projectedMass_continuous_iff_initialExact {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) :
    (∀ᵐ p ∂(projectedLaw (pointLaw Q a)).toMeasure, Continuous (fun t : Time => mass (p t))) ↔
      MassIsExact a := by
  let μ := (pointLaw Q a).toMeasure
  let G := {p : Path OmegaPlus | p 0 = a ∧ ∀ t > 0, MassIsExact (p t)}
  have hG : ∀ᵐ p ∂μ, p ∈ G :=
    (ae_pointLaw_initial Q a).and
      ((ae_exactMass_positive_of_isScalingLimit F Q hScale a ha).mono fun _ hp => hp.2)
  constructor
  · intro h
    rw [projectedLaw, ProbabilityMeasure.toMeasure_map] at h
    have h' := ae_of_ae_map measurable_projectPath.aemeasurable h
    obtain ⟨p, hp, hc⟩ := (hG.and h').exists
    have ht := hc.tendsto 0 |>.comp tendsto_positiveTimeNearZero
    have he := tendsto_nhds_unique ht (tendsto_projectedMass_at_initialTrace p hp.2)
    change MassIsExact (p 0) at he
    rwa [hp.1] at he
  · intro h
    obtain ⟨B,hGB,hBm,hB₀⟩ := exists_measurable_superset_of_null
      (ae_iff.mp hG : μ Gᶜ = 0)
    change Gᶜ ⊆ B at hGB
    have hBG : Bᶜ ⊆ G := by simpa only [compl_compl] using compl_subset_compl.mpr hGB
    let _ := polishSpace_path OmegaPlus
    have hIm : MeasurableSet (projectPath '' Bᶜ) :=
      hBm.compl.image_of_measurable_injOn measurable_projectPath
        ((projectPath_injOn_sameStart_positiveExact a).mono hBG)
    have hB : ∀ᵐ p ∂μ, p ∈ Bᶜ := ae_iff.mpr (by
      change μ (Bᶜ)ᶜ = 0
      rw [compl_compl]
      exact hB₀)
    rw [projectedLaw, ProbabilityMeasure.toMeasure_map]
    have hSupport := (ae_map_iff measurable_projectPath.aemeasurable hIm).mpr
      (hB.mono fun p hp => mem_image_of_mem projectPath hp)
    filter_upwards [hSupport] with q hq
    obtain ⟨p,hp,rfl⟩ := hq
    have hp' := hBG hp
    have he : (fun t => mass (projectPath p t)) = fun t => (gamma (p t) : ℝ) := by
      funext t
      change MassIsExact (p t)
      rcases eq_zero_or_pos t with rfl | ht
      · rwa [hp'.1]
      · exact hp'.2 t ht
    rw [he]
    exact (enhancedTracePath p).continuous

end ISDE
