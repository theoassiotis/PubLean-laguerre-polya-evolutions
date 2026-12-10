module

public import InterlacingDiffusions.Reflection.StieltjesMesh
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! Measurable versions of actual random signed Stieltjes integrals, obtained
from the proved first-order mesh limit. Only the net regulator need be
measurable; no separate measurability of its increasing components is inferred.
This gives no expected L¹/L² bound. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Stochastic

open InterlacingDiffusions.Reflection

variable {Ω : Type*} [MeasurableSpace Ω]

def signedStieltjesIntegral (kL kU : Ω → StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ t in Icc 0 T, L t ω ∂(kL ω).measure) -
    (∫ t in Icc 0 T, L t ω ∂(kU ω).measure)

def signedStieltjesMeshSum (kL kU : Ω → StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, L (uniformTime T n i) ω *
    ((kL ω (uniformTime T n (i + 1)) - kU ω (uniformTime T n (i + 1))) -
      (kL ω (uniformTime T n i) - kU ω (uniformTime T n i)))

theorem stronglyMeasurable_signedStieltjesMeshSum
    (kL kU : Ω → StieltjesFunction ℝ≥0) (L : ℝ≥0 → Ω → ℝ)
    (hL : ∀ t, StronglyMeasurable (L t))
    (hR : ∀ t, StronglyMeasurable (fun ω => kL ω t - kU ω t))
    (T : ℝ≥0) (n : ℕ) : StronglyMeasurable (signedStieltjesMeshSum kL kU L T n) := by
  have h : StronglyMeasurable (∑ i ∈ Finset.range n, fun ω => L (uniformTime T n i) ω *
      ((kL ω (uniformTime T n (i + 1)) - kU ω (uniformTime T n (i + 1))) -
        (kL ω (uniformTime T n i) - kU ω (uniformTime T n i)))) := by
    apply Finset.stronglyMeasurable_sum
    intro i hi
    exact (hL _).mul ((hR _).sub (hR _))
  convert h using 1
  funext ω
  simp [signedStieltjesMeshSum, Finset.sum_apply]

theorem ae_tendsto_signedStieltjesMeshSum
    (P : Measure Ω) (kL kU : Ω → StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t => L t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => signedStieltjesMeshSum kL kU L T n ω) atTop
      (𝓝 (signedStieltjesIntegral kL kU L T ω)) := by
  filter_upwards [hkL, hkU, hLc] with ω hl hu hc
  exact tendsto_uniformStieltjesNetSum (kL ω) (kU ω) hl hu hc

theorem aestronglyMeasurable_signedStieltjesIntegral
    (P : Measure Ω) (kL kU : Ω → StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t => L t ω) (Icc 0 T))
    (hL : ∀ t, StronglyMeasurable (L t))
    (hR : ∀ t, StronglyMeasurable (fun ω => kL ω t - kU ω t)) :
    AEStronglyMeasurable (signedStieltjesIntegral kL kU L T) P :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (stronglyMeasurable_signedStieltjesMeshSum kL kU L hL hR T n).aestronglyMeasurable)
    (ae_tendsto_signedStieltjesMeshSum P kL kU L T hkL hkU hLc)

theorem tendstoInMeasure_signedStieltjesMeshSum
    (P : Measure Ω) [IsFiniteMeasure P] (kL kU : Ω → StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t => L t ω) (Icc 0 T))
    (hL : ∀ t, StronglyMeasurable (L t))
    (hR : ∀ t, StronglyMeasurable (fun ω => kL ω t - kU ω t)) :
    TendstoInMeasure P (signedStieltjesMeshSum kL kU L T) atTop
      (signedStieltjesIntegral kL kU L T) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (stronglyMeasurable_signedStieltjesMeshSum kL kU L hL hR T n).aestronglyMeasurable)
    (ae_tendsto_signedStieltjesMeshSum P kL kU L T hkL hkU hLc)

/-- There is an actual strongly measurable version of the signed integral.
This asserts neither separate measurability of the two pushes nor an L¹ bound. -/
theorem exists_stronglyMeasurable_signedStieltjesIntegral_version
    (P : Measure Ω) (kL kU : Ω → StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t => L t ω) (Icc 0 T))
    (hL : ∀ t, StronglyMeasurable (L t))
    (hR : ∀ t, StronglyMeasurable (fun ω => kL ω t - kU ω t)) :
    ∃ J : Ω → ℝ, StronglyMeasurable J ∧ signedStieltjesIntegral kL kU L T =ᵐ[P] J := by
  have h := aestronglyMeasurable_signedStieltjesIntegral P kL kU L T hkL hkU hLc hL hR
  exact ⟨h.mk _, h.stronglyMeasurable_mk, h.ae_eq_mk⟩

end InterlacingDiffusions.Stochastic
