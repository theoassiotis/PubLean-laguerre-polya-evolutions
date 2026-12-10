module

public import MatrixBougerol.InitiallyKnownItoReversal
public import MatrixBougerol.IndependentInitialEnlargement

/-! Fixed-horizon canonical Itô reversal for an integrand known from a whole
independent Gaussian path. Both filtrations are the literal initial
enlargements, and their Brownian increment conditions are derived. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.IndependentItoReversal

open ExtendedBrownianReversal IndependentInitialEnlargement InitiallyKnownItoReversal

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {W : I → Ω → ℝ}

/-- Reversing the first path preserves independence from the entire second
path, including an arbitrary index type for the latter. -/
theorem indepFun_extendedReversal_wholePath
    (hBW : IndepFun (fun ω t => B t ω) (fun ω i => W i ω) P) (T : ℝ≥0) :
    IndepFun (fun ω t => extendedReversal B T t ω) (fun ω i => W i ω) P := by
  exact hBW.comp
    (φ := fun x : ℝ≥0 → ℝ => fun t =>
      if t ≤ T then x (T - t) - x T else x t - 2 * x T)
    (ψ := id) (measurable_extendedReversal_transform T) measurable_id

/-- An independently known continuous integrand has the canonical fixed-time
reversal identity in two explicitly constructed Brownian filtrations. The full
Gaussian path is revealed initially in each filtration. No amplitude, moment,
or filtration-independence assumption is added to the source driver model.

The reversal convention is `R(t) = B(T-t)-B(T)` for `t ≤ T`, so the reversed
integral has a minus sign. The extension beyond `T` is only an auxiliary actual
Brownian process for the canonical integral construction. -/
theorem independent_ito_reversal [IsProbabilityMeasure P]
    (hB : IsBrownianReal B P) (hW : IsGaussianProcess W P)
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i))
    (hBW : IndepFun (fun ω t => B t ω) (fun ω i => W i ω) P)
    (T : ℝ≥0) (F : ℝ≥0 → Ω → ℝ)
    (hF : ∀ t, StronglyMeasurable[
      MeasurableSpace.comap (fun ω i => W i ω) inferInstance] (F t))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) :
    let mR := fun t => measurable_extendedReversal_eval mB T t
    let hRW := indepFun_extendedReversal_wholePath hBW T
    let ℱ := enlargedFiltration mB mW
    let 𝒢 := enlargedFiltration mR mW
    let hF0 : ∀ t, StronglyMeasurable[ℱ 0] (F t) :=
      fun t => (hF t).mono le_sup_right
    let hG0 : ∀ t, StronglyMeasurable[𝒢 0] (F t) :=
      fun t => (hF t).mono le_sup_right
    continuousLocalIto hB ℱ (stronglyAdapted_B mB mW)
      (fun s t hst => increment_indep_enlarged_past hB.toIsPreBrownianReal hW mB mW hBW hst)
      F (initiallyKnown_adapted ℱ F hF0) hFc T =ᵐ[P]
      fun ω => -continuousLocalIto (extendedReversal_isBrownianReal hB T) 𝒢
        (stronglyAdapted_B mR mW)
        (fun s t hst => increment_indep_enlarged_past
          (extendedReversal_isPreBrownianReal hB.toIsPreBrownianReal T) hW mR mW hRW hst)
        (fun t ω => F (T - t) ω)
        (initiallyKnown_adapted 𝒢 (fun t ω => F (T - t) ω) (fun t => hG0 (T - t)))
        (hFc.mono fun _ h => h.comp (by fun_prop)) T ω := by
  dsimp only
  exact initiallyKnown_ito_reversal hB (enlargedFiltration mB mW)
    (stronglyAdapted_B mB mW)
    (fun s t hst => increment_indep_enlarged_past hB.toIsPreBrownianReal hW mB mW hBW hst)
    T (enlargedFiltration (fun t => measurable_extendedReversal_eval mB T t) mW)
    (stronglyAdapted_B (fun t => measurable_extendedReversal_eval mB T t) mW)
    (fun s t hst => increment_indep_enlarged_past
      (extendedReversal_isPreBrownianReal hB.toIsPreBrownianReal T) hW
      (fun t => measurable_extendedReversal_eval mB T t) mW
      (indepFun_extendedReversal_wholePath hBW T) hst)
    F (fun t => (hF t).mono le_sup_right) (fun t => (hF t).mono le_sup_right) hFc

end MatrixBougerol.IndependentItoReversal
