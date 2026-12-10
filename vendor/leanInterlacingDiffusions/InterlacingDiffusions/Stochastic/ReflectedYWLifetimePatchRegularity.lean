module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic

/-! Actual local continuity and bounded variation of patched prefixes on
compact intervals strictly before a covered lifetime. No terminal claim. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- Strict clock coverage gives actual continuity at every pre-lifetime
time, including its right neighbourhood, on one common event. -/
theorem ywLifetime_continuousAt_before_of_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0) (ζ : Ω → WithTop ℝ≥0)
    (hcover : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → ∃ n, t < τ n ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hprefix : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω → X n t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      ContinuousAt (fun s => Y s ω) t := by
  filter_upwards [ae_all_iff.mpr hXc, ae_all_iff.mpr hprefix] with ω hc hp t ht
  obtain ⟨n, hn⟩ := hcover ω t ht
  apply (hc n).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact (hp n s hs.le).symm

/-- Prefix agreement and actual clock coverage transport continuity to every
compact interval strictly before the lifetime, on a common event. -/
theorem ywLifetime_continuousOn_before_of_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0) (ζ : Ω → WithTop ℝ≥0)
    (hcover : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → ∃ n, t ≤ τ n ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hprefix : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω → X n t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < ζ ω →
      ContinuousOn (fun t => Y t ω) (Iic T) := by
  filter_upwards [ae_all_iff.mpr hXc, ae_all_iff.mpr hprefix] with ω hc hp T hT
  obtain ⟨n, hn⟩ := hcover ω T hT
  apply (hc n).continuousOn.congr
  intro t ht
  exact (hp n t (ht.trans hn)).symm

/-- Actual increasing prefix pushes give increasing patched pushes locally. -/
theorem ywLifetime_monotoneOn_before_of_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0) (ζ : Ω → WithTop ℝ≥0)
    (hcover : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → ∃ n, t ≤ τ n ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun t => X n t ω))
    (hprefix : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω → X n t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < ζ ω →
      MonotoneOn (fun t => Y t ω) (Iic T) := by
  filter_upwards [ae_all_iff.mpr hXm, ae_all_iff.mpr hprefix] with ω hm hp T hT
  obtain ⟨n, hn⟩ := hcover ω T hT
  intro s hs t ht hst
  dsimp only
  rw [← hp n s (hs.trans hn), ← hp n t (ht.trans hn)]
  exact hm n hst

/-- Increasing real paths on a bounded time prefix have finite variation
there, using their actual finite endpoint values. -/
theorem boundedVariationOn_Iic_of_monotoneOn (Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hmono : MonotoneOn Y (Iic T)) : BoundedVariationOn Y (Iic T) := by
  apply hmono.boundedVariationOn (C := max |Y 0| |Y T|)
  intro t ht
  have hlo : Y 0 ≤ Y t := hmono (show 0 ∈ Iic T by exact mem_Iic.mpr bot_le) ht bot_le
  have hhi : Y t ≤ Y T := hmono ht le_rfl ht
  apply abs_le.mpr
  constructor
  · have h0 := neg_abs_le (Y 0)
    have hmax := le_max_left |Y 0| |Y T|
    linarith
  · exact hhi.trans ((le_abs_self (Y T)).trans (le_max_right _ _))

/-- Finite variation of the actual patched pushes is derived on each
compact strictly before lifetime, with no finite terminal regulator premise. -/
theorem ywLifetime_boundedVariationOn_before_of_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0) (ζ : Ω → WithTop ℝ≥0)
    (hcover : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → ∃ n, t ≤ τ n ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun t => X n t ω))
    (hprefix : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω → X n t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < ζ ω →
      BoundedVariationOn (fun t => Y t ω) (Iic T) := by
  filter_upwards [ywLifetime_monotoneOn_before_of_prefix P τ ζ hcover X Y hXm hprefix]
    with ω hm T hT
  exact boundedVariationOn_Iic_of_monotoneOn _ T (hm T hT)

end InterlacingDiffusions.Stochastic
