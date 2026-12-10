module

public import GLNSpde.Finite.LogDoobBrownian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real density for the finite-horizon Doob law, with its actual stopping
identity at the first collision. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal
open scoped NNReal ENNReal

namespace GLNSpde

variable {n : ℕ}

/-- The signed weight without collision killing. -/
def glLogSignedDensity (θ : ℝ) (x : StrictY n)
    (t : ℝ≥0) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-glVandermondeRate θ n * (t : ℝ)) *
    glLogVandermonde (constructedIndependentLogBrownian θ x.val t ω) / glLogVandermonde x.val

/-- The killed weight is a nonnegative derivative of the finite-horizon law
with respect to the original Brownian law. -/
def glLogKilledDensity (θ : ℝ) (x : StrictY n)
    (t : ℝ≥0) : ConstructedLogBrownianSpace n → ℝ :=
  (collisionEvent (constructedIndependentLogBrownian θ x.val) t)ᶜ.indicator
    (glLogSignedDensity θ x t)

private theorem strict_at_of_survival (θ : ℝ) (x : StrictY n)
    (t : ℝ≥0) (ω : ConstructedLogBrownianSpace n)
    (hω : ω ∉ collisionEvent (constructedIndependentLogBrownian θ x.val) t) :
    StrictMono (constructedIndependentLogBrownian θ x.val t ω) := by
  apply strictMono_of_no_collision (fun u => constructedIndependentLogBrownian θ x.val u ω)
    (constructedIndependentLogBrownian_continuous θ x.val ω)
    ((constructedIndependentLogBrownian_zero θ x.val ω).symm ▸ x.property)
  intro u hu
  by_contra hn
  exact hω ⟨u, hu, hn⟩

theorem glLogKilledDensity_nonneg (θ : ℝ) (x : StrictY n)
    (t : ℝ≥0) (ω : ConstructedLogBrownianSpace n) :
    0 ≤ glLogKilledDensity θ x t ω := by
  by_cases hω : ω ∈ (collisionEvent (constructedIndependentLogBrownian θ x.val) t)ᶜ
  · rw [glLogKilledDensity, indicator_of_mem hω, glLogSignedDensity]
    have hx : 0 < glLogVandermonde x.val :=
      vandermonde_pos (Real.exp_strictMono.comp x.property)
    have hy : 0 < glLogVandermonde (constructedIndependentLogBrownian θ x.val t ω) :=
      vandermonde_pos (Real.exp_strictMono.comp (strict_at_of_survival θ x t ω hω))
    positivity
  · rw [glLogKilledDensity, indicator_of_notMem hω]

theorem glLogKilledDensity_adapted (θ : ℝ) (x : StrictY n) :
    StronglyAdapted (constructedLogBrownianFiltration n) (glLogKilledDensity θ x) := by
  intro t
  apply Measurable.stronglyMeasurable
  apply Measurable.indicator _ (measurableSet_collisionEvent
    (constructedLogBrownianFiltration n) _
    (constructedIndependentLogBrownian_adapted θ x.val)
    (constructedIndependentLogBrownian_continuous θ x.val) t).compl
  exact (continuous_glLogVandermonde.measurable.comp
    ((constructedIndependentLogBrownian_adapted θ x.val) t).measurable).const_mul _ |>.div_const _

theorem constructedLogDoobMeasure_eq_withDensity (θ : ℝ) (x : StrictY n) (t : ℝ≥0) :
    constructedLogDoobMeasure θ x t = (constructedLogBrownianMeasure n).withDensity
      (fun ω => ENNReal.ofReal (glLogKilledDensity θ x t ω)) := by
  have hC : MeasurableSet (collisionEvent (constructedIndependentLogBrownian θ x.val) t) :=
    (constructedLogBrownianFiltration n).le t _
      (measurableSet_collisionEvent (constructedLogBrownianFiltration n) _
        (constructedIndependentLogBrownian_adapted θ x.val)
        (constructedIndependentLogBrownian_continuous θ x.val) t)
  rw [constructedLogDoobMeasure, glLogDoobPathMeasure, ← withDensity_indicator hC.compl]
  apply congrArg ((constructedLogBrownianMeasure n).withDensity)
  funext ω
  by_cases hω : ω ∈ (collisionEvent (constructedIndependentLogBrownian θ x.val) t)ᶜ
  · rw [glLogKilledDensity, indicator_of_mem hω, indicator_of_mem hω]
    rfl
  · rw [glLogKilledDensity, indicator_of_notMem hω, indicator_of_notMem hω, ENNReal.ofReal_zero]

theorem integrable_glLogKilledDensity (θ : ℝ) (x : StrictY n) (t : ℝ≥0) :
    Integrable (glLogKilledDensity θ x t) (constructedLogBrownianMeasure n) := by
  have h1 : (∫⁻ ω, ENNReal.ofReal (glLogKilledDensity θ x t ω)
      ∂constructedLogBrownianMeasure n) = 1 := by
    calc
      _ = ((constructedLogBrownianMeasure n).withDensity
          (fun ω => ENNReal.ofReal (glLogKilledDensity θ x t ω))) univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [← constructedLogDoobMeasure_eq_withDensity, measure_univ]
  refine ⟨((glLogKilledDensity_adapted θ x t).mono
    ((constructedLogBrownianFiltration n).le t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_eq_ofReal (glLogKilledDensity_nonneg θ x t _), h1,
    ENNReal.one_lt_top]

theorem setIntegral_glLogKilledDensity (θ : ℝ) (x : StrictY n) (t : ℝ≥0)
    {A : Set (ConstructedLogBrownianSpace n)} (hA : MeasurableSet A) :
    (∫ ω in A, glLogKilledDensity θ x t ω ∂constructedLogBrownianMeasure n) =
      (constructedLogDoobMeasure θ x t).real A := by
  rw [Measure.real, constructedLogDoobMeasure_eq_withDensity, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_glLogKilledDensity θ x t).integrableOn
      (ae_of_all _ (glLogKilledDensity_nonneg θ x t))]
  rw [ENNReal.toReal_ofReal (integral_nonneg (glLogKilledDensity_nonneg θ x t))]

/-- The transition-kernel normalization and restart establish the actual
density martingale in the original Brownian filtration. -/
theorem glLogKilledDensity_martingale (θ : ℝ) (x : StrictY n) :
    Martingale (glLogKilledDensity θ x) (constructedLogBrownianFiltration n)
      (constructedLogBrownianMeasure n) := by
  let F := constructedLogBrownianFiltration n
  have hm := glLogKilledDensity_adapted θ x
  have hi := integrable_glLogKilledDensity θ x
  refine ⟨hm, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable).symm⟩
  intro A hA _
  rw [setIntegral_glLogKilledDensity θ x t (F.le s _ hA),
    setIntegral_glLogKilledDensity θ x s (F.le s _ hA), Measure.real, Measure.real,
    constructedLogDoobMeasure_consistent θ x hst hA]

theorem glLogSignedDensity_eq_zero_of_collision (θ : ℝ) (x : StrictY n)
    (u : ℝ≥0) (ω : ConstructedLogBrownianSpace n)
    (h : ¬ Function.Injective (constructedIndependentLogBrownian θ x.val u ω)) :
    glLogSignedDensity θ x u ω = 0 := by
  have he : glLogVandermonde (constructedIndependentLogBrownian θ x.val u ω) = 0 := by
    by_contra hn
    have hi := Matrix.det_vandermonde_ne_zero_iff.mp hn
    exact h (fun _ _ hj => hi (congrArg Real.exp hj))
  simp [glLogSignedDensity, he]

/-- For all deterministic times before a cap, the killed weight is
exactly the signed weight stopped at the actual first collision. -/
theorem glLogKilledDensity_eq_stopped (θ : ℝ) (x : StrictY n)
    {t T : ℝ≥0} (htT : t ≤ T) (ω : ConstructedLogBrownianSpace n) :
    glLogKilledDensity θ x t ω =
      glLogSignedDensity θ x
        (min t (cappedCollisionTime (constructedIndependentLogBrownian θ x.val) T ω)) ω := by
  let X := constructedIndependentLogBrownian θ x.val
  let τ := cappedCollisionTime X T ω
  have hc := constructedIndependentLogBrownian_continuous θ x.val ω
  have ht_hit : ∀ u, u ≤ T → ¬ Function.Injective (X u ω) → τ ≤ u := by
    intro u hu hbad
    change boundedClosedExitTime (fun s ω => collisionSensor (X s ω)) T ω ≤ u
    exact csInf_le ⟨0, fun _ _ => bot_le⟩
      (Or.inl ⟨hu, (collisionSensor_nonpos_iff _).mpr hbad⟩)
  by_cases hω : ω ∈ collisionEvent X t
  · obtain ⟨u, hu, hbad⟩ := hω
    have hτ : τ ≤ t := (ht_hit u (hu.trans htT) hbad).trans hu
    have hbadτ := not_injective_at_cappedCollisionTime X T ω hc ⟨u, hu.trans htT, hbad⟩
    change (collisionEvent X t)ᶜ.indicator (glLogSignedDensity θ x t) ω =
      glLogSignedDensity θ x (min t τ) ω
    rw [indicator_of_notMem (show ω ∉ (collisionEvent X t)ᶜ from
        not_not_intro ⟨u, hu, hbad⟩),
      min_eq_right hτ, glLogSignedDensity_eq_zero_of_collision θ x _ ω hbadτ]
  · have hτ : t ≤ τ := by
      by_contra! hlt
      have hlt' := hlt.trans_le htT
      have hbadτ : ¬ Function.Injective (X τ ω) :=
        (collisionSensor_nonpos_iff _).mp (boundedClosedExitTime_touch _ T ω
          (continuous_collisionSensor.comp hc) hlt')
      exact hω ⟨τ, hlt.le, hbadτ⟩
    change (collisionEvent X t)ᶜ.indicator (glLogSignedDensity θ x t) ω =
      glLogSignedDensity θ x (min t τ) ω
    rw [indicator_of_mem hω, min_eq_left hτ]

theorem glLogKilledDensity_continuous (θ : ℝ) (x : StrictY n)
    (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => glLogKilledDensity θ x t ω) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := t + 1
  have htT : t < T := lt_add_of_pos_right _ zero_lt_one
  let τ := cappedCollisionTime (constructedIndependentLogBrownian θ x.val) T ω
  have hc₀ : Continuous (fun u => glLogSignedDensity θ x u ω) :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_glLogVandermonde.comp (constructedIndependentLogBrownian_continuous θ x.val ω))).div_const _
  have hc : Continuous (fun u => glLogSignedDensity θ x (min u τ) ω) := by
    exact hc₀.comp (continuous_id.min continuous_const)
  apply hc.continuousAt.congr
  filter_upwards [Iio_mem_nhds htT] with u hu
  exact (glLogKilledDensity_eq_stopped θ x (mem_Iio.mp hu).le ω).symm

end GLNSpde
