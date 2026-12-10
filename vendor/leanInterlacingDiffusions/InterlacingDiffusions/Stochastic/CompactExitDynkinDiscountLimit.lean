module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitIntegrals
import Mathlib.Tactic

/-! The actual common compact process has integrable uncapped discounted
occupation, obtained from its genuine capped SDE occupations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The literal discounted occupation of the common actual path until its
possibly infinite genuine physical exit. -/
def discountOccupation (rate : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  scalarDiscountOccupation (fun t => F.path t ω) (F.exitTime ω) rate f

/-- The actual supplied SDE occupation at its own genuine capped exit. -/
def cappedDiscountOccupation (n : ℕ) (rate : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
    Real.exp (-rate*r)*f ((F.prefix_data n).path r.toNNReal ω)

variable {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)

include R hlx hxu hI in
theorem cappedDiscountOccupation_eq (rate : ℝ) (f : ℝ → ℝ) :
    ∀ᵐ ω ∂P, ∀ n, F.cappedDiscountOccupation n rate f ω =
      scalarDiscountOccupation (fun t => F.path t ω) (F.clock n ω) rate f := by
  filter_upwards [F.path_original_prefix R hlx hxu hI] with ω hp n
  rw [scalarDiscountOccupation_finite]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [hp n r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

include R hlx hxu hI in
theorem discountOccupation_convergence (rate : ℝ) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l u))
    (D : ℝ≥0) (hD : ∀ z ∈ Icc l u, ‖f z‖ ≤ (D : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => F.cappedDiscountOccupation n rate f ω) atTop
      (𝓝 (F.discountOccupation rate f ω)) := by
  filter_upwards [F.cappedDiscountOccupation_eq R hlx hxu hI rate f,
    F.path_continuous R hlx hxu hI,F.path_mem_compact R hlx hxu hI,
    F.clock_indicator_eventually R hlx hxu hI] with ω he hc hb hi
  have hh := scalarDiscountOccupation_tendsto (fun t => F.path t ω) hc rate hRate f
    (hf.comp_continuous hc hb) D (fun t => hD _ (hb t)) (fun n => F.clock n ω) (F.exitTime ω) hi
  exact hh.congr (fun n => (he n).symm)

include R hlx hxu hI in
/-- Passing both time integration and expectation through the actual capped
occupations is justified by the same deterministic exponential majorant. -/
theorem discountOccupation_integrable_tendsto (rate : ℝ) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l u))
    (D : ℝ≥0) (hD : ∀ z ∈ Icc l u, ‖f z‖ ≤ (D : ℝ))
    (hcap : ∀ n, Integrable (F.cappedDiscountOccupation n rate f) P) :
    Integrable (F.discountOccupation rate f) P ∧
      Tendsto (fun n => ∫ ω, F.cappedDiscountOccupation n rate f ω ∂P) atTop
        (𝓝 (∫ ω, F.discountOccupation rate f ω ∂P)) := by
  let M := ∫ r in Ioi (0 : ℝ), Real.exp (-rate*r)*(D : ℝ)
  have hlim := F.discountOccupation_convergence R hlx hxu hI rate hRate f hf D hD
  have hbd : ∀ᵐ ω ∂P, ‖F.discountOccupation rate f ω‖ ≤ M ∧
      ∀ n, ‖F.cappedDiscountOccupation n rate f ω‖ ≤ M := by
    filter_upwards [F.path_continuous R hlx hxu hI,F.path_mem_compact R hlx hxu hI,
      F.cappedDiscountOccupation_eq R hlx hxu hI rate f] with ω hc hb he
    have hh (τ) := (scalarDiscountOccupation_integrable_bound (fun t => F.path t ω) hc
      rate hRate f (hf.comp_continuous hc hb) D (fun t => hD _ (hb t)) τ).2
    exact ⟨hh _,fun n => (he n) ▸ hh _⟩
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hcap n).aestronglyMeasurable) hlim
  refine ⟨(integrable_const M).mono' hm (hbd.mono fun _ h => h.1),?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hcap n).aestronglyMeasurable) (integrable_const M)
    (fun n => hbd.mono fun _ h => h.2 n) hlim

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
