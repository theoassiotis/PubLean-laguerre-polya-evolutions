module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingThreshold
public import InterlacingDiffusions.Kernel.CoalescingCDFStopped
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional path-law inputs to the coalescing CDF argument. They permit
the same induction for conservative boundary continuations. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The literal whole path after the given sample-dependent shift. -/
def continuousFuturePath {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (r : Ω → ℝ≥0) (ω : Ω) :
    ContinuousMap ℝ≥0 ℝ :=
  ⟨fun t => X (r ω+t) ω, (hc ω).comp (continuous_const.add continuous_id)⟩

/-- Full laws of the actual coordinate paths for each finite subset. The
whole-path conditional law retains the actual time remaining after a bounded
stop. Scalar mass is conserved, whether or not any endpoint is absorbing. -/
structure ScalarCoalescingRestartFamily {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (q : ℝ≥0 → ℝ → Measure ℝ) where
  path : ι → ℝ → ℝ≥0 → Ω → ℝ
  adapted : ∀ i x, StronglyAdapted ℱ (path i x)
  continuous_path : ∀ i x ω, Continuous (fun t => path i x t ω)
  initial : ∀ i x ω, path i x 0 ω = x
  kernel : ∀ n, (Fin n ↪ ι) → Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)
  kernel_markov : ∀ n j, IsMarkovKernel (kernel n j)
  pathLaw : ∀ n (j : Fin n ↪ ι) x, kernel n j x =
    Measure.map (fun ω i => (⟨fun t => path (j i) (x i) t ω,
      continuous_path (j i) (x i) ω⟩ : ContinuousMap ℝ≥0 ℝ)) P
  terminalLaw : ∀ n (j : Fin n ↪ ι) x t,
    Measure.map (fun w : Fin n → ContinuousMap ℝ≥0 ℝ => fun i => w i t) (kernel n j x) =
      Measure.pi (fun i => q t (x i))
  stoppedLaw : ∀ n (j : Fin n ↪ ι) (x : Fin n → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (T : ℝ≥0)
    (_hCap : ∀ ω, r ω ≤ T) {A : Set Ω} (_hA : MeasurableSet[hr.measurableSpace] A),
    Measure.map (fun ω => (T-r ω, fun i =>
      continuousFuturePath (path (j i) (x i)) (continuous_path (j i) (x i)) r ω)) (P.restrict A) =
      (Measure.map (fun ω => (T-r ω, fun i => path (j i) (x i) (r ω) ω)) (P.restrict A)).bind
        ((Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ kernel n j)

namespace ScalarCoalescingRestartFamily

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {q : ℝ≥0 → ℝ → Measure ℝ}
  (U : ScalarCoalescingRestartFamily (ι := ι) P ℱ q)
  {n : ℕ} (j : Fin n ↪ ι)

private theorem integral_parameter_kernel {H D W : Type*}
    [MeasurableSpace H] [MeasurableSpace D] [MeasurableSpace W]
    (K : Kernel D W) [IsMarkovKernel K] (f : H × W → ℝ) (hf : Measurable f)
    (p : H × D) :
    ∫ w, f w ∂(((Kernel.id : Kernel H H) ∥ₖ K) p) =
      ∫ w, f (p.1,w) ∂K p.2 := by
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]

/-- Integrate any bounded measurable readout at the actual stopped restart
and keep the random remaining duration in the readout. -/
theorem integral_stopped_path_test (x : Fin n → ℝ)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hCap : ∀ ω, r ω ≤ T) {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A)
    (f : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ w, ‖f w‖ ≤ M) :
    ∫ ω in A, f (T-r ω,fun i => continuousFuturePath (U.path (j i) (x i))
      (U.continuous_path (j i) (x i)) r ω) ∂P =
      ∫ ω in A, ∫ w, f (T-r ω,w) ∂U.kernel n j (fun i => U.path (j i) (x i) (r ω) ω) ∂P := by
  let v (ω : Ω) := T-r ω
  let y (ω : Ω) (i : Fin n) := U.path (j i) (x i) (r ω) ω
  let W (ω : Ω) (i : Fin n) := continuousFuturePath (U.path (j i) (x i))
    (U.continuous_path (j i) (x i)) r ω
  let K := U.kernel n j
  let _ : IsMarkovKernel K := U.kernel_markov n j
  let J : Kernel (ℝ≥0 × (Fin n → ℝ)) (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) :=
    (Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ K
  let R := Measure.map (fun ω => (v ω,y ω)) (P.restrict A)
  have hrm := stopping_time_nnreal_measurable hr
  have hv : Measurable v := measurable_const.sub hrm
  have hm (i : Fin n) : Measurable (uncurry (U.path (j i) (x i))) :=
    measurable_uncurry_of_continuous_of_measurable (U.continuous_path (j i) (x i))
      (fun t => (((U.adapted (j i) (x i)) t).mono (ℱ.le t)).measurable)
  have hy : Measurable y := Measurable.of_eval fun i =>
    (hm i).comp (hrm.prodMk measurable_id)
  have hW : Measurable W := Measurable.of_eval fun i =>
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      (hm i).comp ((hrm.add measurable_const).prodMk measurable_id)
  have hLaw : Measure.map (fun ω => (v ω,W ω)) (P.restrict A) = J ∘ₘ R :=
    U.stoppedLaw n j x hr T hCap hA
  have hInt : Integrable f (J ∘ₘ R) :=
    (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ hM)
  have hOuter : Measurable (fun p => ∫ w, f w ∂J p) :=
    hf.stronglyMeasurable.integral_kernel.measurable
  calc
    _ = ∫ w, f w ∂(J ∘ₘ R) := by
      rw [← hLaw, integral_map (hv.prodMk hW).aemeasurable hf.aestronglyMeasurable]
    _ = ∫ p, (∫ w, f w ∂J p) ∂R := by
      rw [Measure.comp_eq_comp_const_apply]
      rw [Kernel.integral_comp (by simpa only [Measure.comp_eq_comp_const_apply] using hInt)]
      simp only [Kernel.const_apply]
    _ = _ := by
      rw [integral_map (hv.prodMk hy).aemeasurable hOuter.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω => integral_parameter_kernel K f hf (v ω,y ω))

omit [IsProbabilityMeasure P] in
/-- Joint measurability of the integrated elapsed-time readout. -/
theorem measurable_integral_path_test
    (f : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) → ℝ) (hf : Measurable f) :
    Measurable (fun p : ℝ≥0 × (Fin n → ℝ) => ∫ w, f (p.1,w) ∂U.kernel n j p.2) := by
  let _ : IsMarkovKernel (U.kernel n j) := U.kernel_markov n j
  simp_rw [← integral_parameter_kernel (U.kernel n j) f hf]
  exact hf.stronglyMeasurable.integral_kernel.measurable

end ScalarCoalescingRestartFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
