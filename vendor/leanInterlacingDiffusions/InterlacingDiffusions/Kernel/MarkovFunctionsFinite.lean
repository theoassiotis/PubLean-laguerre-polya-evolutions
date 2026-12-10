module

public import InterlacingDiffusions.Kernel.MarkovFunctions
import Mathlib.Tactic

/-! Deriving observed finite-past transition laws from genuine latent
finite-dimensional laws, fibre support and intertwining. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

variable {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]

theorem markovTimePairs_ordered (s : ℝ≥0) (ts : List ℝ≥0)
    (hs : ∀ t ∈ ts, s ≤ t) (hts : ts.Pairwise (· ≤ ·)) :
    ∀ i ∈ markovTimePairs s ts, i.1 ≤ i.2 := by
  induction ts generalizing s with
  | nil => simp [markovTimePairs]
  | cons t ts ih =>
    rw [List.pairwise_cons] at hts
    intro i hi
    simp only [markovTimePairs, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact hs t (by simp)
    · exact ih t hts.1 hts.2 i hi

theorem markovLastTime_le (s : ℝ≥0) (ts : List ℝ≥0) (t : ℝ≥0)
    (hs : s ≤ t) (hts : ∀ r ∈ ts, r ≤ t) : markovLastTime s ts ≤ t := by
  induction ts generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    exact ih r (hts r (by simp)) (fun q hq => hts q (by simp [hq]))

theorem observedChain_intertwining_on_list {ι : Type*}
    (P : ι → Kernel A A) (Q : ι → Kernel B B) (Λ : Kernel A B)
    [∀ i, IsSFiniteKernel (P i)] [∀ i, IsSFiniteKernel (Q i)] [IsSFiniteKernel Λ]
    {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (w : ι → A → ℝ≥0) (hw : ∀ i, Measurable (w i)) (is : List ι)
    (hintertwine : ∀ i ∈ is, Λ ∘ₖ P i = Q i ∘ₖ Λ) :
    Λ ∘ₖ observedChain P w is = observedChain Q (fun i => w i ∘ φ) is ∘ₖ Λ := by
  induction is with
  | nil => simp [observedChain]
  | cons i is ih =>
    have hhead := hintertwine i (by simp)
    have htail := ih (fun j hj => hintertwine j (by simp [hj]))
    dsimp only [observedChain]
    rw [← Kernel.comp_assoc, htail, Kernel.comp_assoc,
      observedKernel_intertwining (P i) (Q i) Λ hφ hsupport hhead (hw i),
      ← Kernel.comp_assoc]

/-- Intertwining transports the actual weighted chronological chain,
requiring intertwining only for forward time pairs. -/
theorem markovFiniteObservationKernel_intertwining
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (w : ℝ≥0 → A → ℝ≥0) (hw : ∀ t, Measurable (w t))
    (ts : List ℝ≥0) (hts : ts.Pairwise (· ≤ ·)) (t : ℝ≥0) (ht : ∀ r ∈ ts, r ≤ t) :
    Λ ∘ₖ markovFiniteObservationKernel P w ts t =
      markovFiniteObservationKernel Q (fun r => w r ∘ φ) ts t ∘ₖ Λ := by
  have hchain := observedChain_intertwining_on_list
    (fun i : ℝ≥0 × ℝ≥0 => P.kernel i.1 i.2)
    (fun i : ℝ≥0 × ℝ≥0 => Q.kernel i.1 i.2) Λ hφ hsupport
    (fun i => w i.2) (fun i => hw i.2) (markovTimePairs 0 ts)
    (fun i hi => hintertwine i.1 i.2 (markovTimePairs_ordered 0 ts (fun _ _ => bot_le) hts i hi))
  have hlast : markovLastTime 0 ts ≤ t := markovLastTime_le 0 ts t bot_le ht
  unfold markovFiniteObservationKernel
  rw [← Kernel.comp_assoc, hintertwine _ _ hlast, Kernel.comp_assoc,
    hchain, ← Kernel.comp_assoc]

/-- Chapman–Kolmogorov holds after any fixed finite observation history. -/
theorem markovFiniteObservationKernel_future
    (P : MarkovTransitionFamily A) (w : ℝ≥0 → A → ℝ≥0)
    (ts : List ℝ≥0) (s t : ℝ≥0) (hs : ∀ r ∈ ts, r ≤ s) (hst : s ≤ t) :
    markovFiniteObservationKernel P w ts t =
      P.kernel s t ∘ₖ markovFiniteObservationKernel P w ts s := by
  unfold markovFiniteObservationKernel
  rw [← Kernel.comp_assoc, P.composition _ _ _ (markovLastTime_le 0 ts s bot_le hs) hst]


theorem isFiniteKernel_markovFiniteObservationKernel
    (P : MarkovTransitionFamily A) (w : ℝ≥0 → A → ℝ≥0)
    (hw : ∀ t a, w t a ≤ 1) (ts : List ℝ≥0) (t : ℝ≥0) :
    IsFiniteKernel (markovFiniteObservationKernel P w ts t) := by
  let := isFiniteKernel_observedChain
    (fun i : ℝ≥0 × ℝ≥0 => P.kernel i.1 i.2) (fun i => w i.2)
    (fun i a => hw i.2 a) (markovTimePairs 0 ts)
  unfold markovFiniteObservationKernel
  infer_instance

/-- An actual latent process with the full-state transition FDD has the
linked initial law. This follows from the empty schedule and diagonal identity. -/
theorem HasMarkovFiniteDimensionalLaws.initial
    {μ : Measure Ω} {Z : ℝ≥0 → Ω → B} {ν : Measure B} {Q : MarkovTransitionFamily B}
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q) : μ.map (Z 0) = ν := by
  have h := hFDD [] (by simp) 0 (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  simpa [markovCylinder, markovFiniteObservationKernel, markovTimePairs,
    markovLastTime, observedChain, Q.identity] using h

/-- The link law after arbitrary finite observed history is DERIVED from the
actual latent joint FDD and the checked chronological kernel algebra. -/
theorem markovFunctions_finite_link_law
    (μ : Measure Ω) (ν : Measure A)
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q)
    (ts : List ℝ≥0) (hts : ts.Pairwise (· ≤ ·)) (t : ℝ≥0) (ht : ∀ r ∈ ts, r ≤ t)
    (U : ℝ≥0 → Set A) (hU : ∀ r, MeasurableSet (U r)) :
    (μ.restrict (markovCylinder (fun r ω => φ (Z r ω)) ts U)).map (Z t) =
      Λ ∘ₘ (markovFiniteObservationKernel P (fun r => (U r).indicator (fun _ => 1)) ts t ∘ₘ ν) := by
  have hlatent := hFDD ts hts t ht (fun r => φ ⁻¹' U r) (fun r => hφ (hU r))
  have hw (r) : Measurable ((U r).indicator (fun _ : A => (1 : ℝ≥0))) :=
    measurable_const.indicator (hU r)
  have hchain := markovFiniteObservationKernel_intertwining P Q Λ hφ hsupport hintertwine
    (fun r => (U r).indicator (fun _ => 1)) hw ts hts t ht
  have hweights : (fun r => (φ ⁻¹' U r).indicator (fun _ : B => (1 : ℝ≥0))) =
      (fun r => ((U r).indicator (fun _ : A => (1 : ℝ≥0))) ∘ φ) := by
    funext r b
    by_cases hb : φ b ∈ U r <;> simp [Set.indicator, hb]
  rw [hweights] at hlatent
  change (μ.restrict (markovCylinder Z ts (fun r => φ ⁻¹' U r))).map (Z t) = _
  rw [hlatent, Measure.comp_assoc, ← hchain, ← Measure.comp_assoc]

/-- Actual finite observed marginal laws, with the initial link integrated
out by its genuine fibre support. -/
theorem markovFunctions_finite_observed_law
    (μ : Measure Ω) (ν : Measure A) [IsFiniteMeasure ν]
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q)
    (ts : List ℝ≥0) (hts : ts.Pairwise (· ≤ ·)) (t : ℝ≥0) (ht : ∀ r ∈ ts, r ≤ t)
    (U : ℝ≥0 → Set A) (hU : ∀ r, MeasurableSet (U r)) :
    (μ.restrict (markovCylinder (fun r ω => φ (Z r ω)) ts U)).map (fun ω => φ (Z t ω)) =
      markovFiniteObservationKernel P (fun r => (U r).indicator (fun _ => 1)) ts t ∘ₘ ν := by
  let := isFiniteKernel_markovFiniteObservationKernel P
    (fun r => (U r).indicator (fun _ => 1)) (by intro r a; by_cases ha : a ∈ U r <;> simp [ha]) ts t
  change (μ.restrict (markovCylinder (fun r ω => φ (Z r ω)) ts U)).map (φ ∘ Z t) = _
  rw [← Measure.map_map hφ (hZ t),
    markovFunctions_finite_link_law μ ν P Q Λ hφ hsupport hintertwine Z hFDD ts hts t ht U hU,
    link_observed_law _ Λ hφ hsupport]

/-- The genuine finite-past transition law of the observed process. This is
an OUTPUT of latent FDD, fibre support and intertwining, not a process input. -/
theorem markovFunctions_finite_future_law
    (μ : Measure Ω) (ν : Measure A) [IsFiniteMeasure ν]
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] {φ : B → A} (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q)
    (ts : List ℝ≥0) (hts : ts.Pairwise (· ≤ ·)) (s t : ℝ≥0)
    (hs : ∀ r ∈ ts, r ≤ s) (hst : s ≤ t)
    (U : ℝ≥0 → Set A) (hU : ∀ r, MeasurableSet (U r)) :
    (μ.restrict (markovCylinder (fun r ω => φ (Z r ω)) ts U)).map (fun ω => φ (Z t ω)) =
      P.kernel s t ∘ₘ
        ((μ.restrict (markovCylinder (fun r ω => φ (Z r ω)) ts U)).map (fun ω => φ (Z s ω))) := by
  rw [markovFunctions_finite_observed_law μ ν P Q Λ hφ hsupport hintertwine Z hZ hFDD
      ts hts t (fun r hr => (hs r hr).trans hst) U hU,
    markovFunctions_finite_observed_law μ ν P Q Λ hφ hsupport hintertwine Z hZ hFDD
      ts hts s hs U hU,
    markovFiniteObservationKernel_future P _ ts s t hs hst, ← Measure.comp_assoc]

end InterlacingDiffusions
