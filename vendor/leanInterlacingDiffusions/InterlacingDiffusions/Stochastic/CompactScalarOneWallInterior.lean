module

public import InterlacingDiffusions.Stochastic.CompactScalarOneWallUniqueness

/-! On every compact interior segment the constructed physical reflection
agrees with the original unreflected equation through its first exit. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ} {ξ : Ω → ℝ}

/-- Before the literal exit from a smaller interior interval, the actual
physical regulator vanishes. Its continuity includes the exit time. -/
theorem CompactScalarOneWallSolution.push_zero_on_interior_prefix
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)
    {p q : ℝ} (hp : l ≤ p) (hq : q ≤ u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ scalarInteriorExit (fun r ω => S.path ω r) p q T ω,
      S.push ω t = 0 := by
  let X : ℝ≥0 → Ω → ℝ := fun r ω => S.path ω r
  let τ := scalarInteriorExit X p q T
  filter_upwards [S.contact] with ω hcontact t ht
  by_cases hτ : τ ω = 0
  · have h0 : t = 0 := le_antisymm (hτ ▸ ht) bot_le
    rw [h0, S.push_zero]
  have hAvoid (s : ℝ≥0) (hs : s < τ ω) : X s ω ≠ (if isLower then l else u) := by
    have h := boundedClosedExitTime_before (scalarInteriorSensor X p q) T ω s hs
    change 0 < min (X s ω - p) (q - X s ω) at h
    obtain ⟨hL, hU⟩ := lt_min_iff.mp h
    cases isLower
    · exact ne_of_lt ((sub_pos.mp hU).trans_le hq)
    · exact ne_of_gt (hp.trans_lt (sub_pos.mp hL))
  have hz (s : ℝ≥0) (hs : s < τ ω) : S.push ω s = 0 := by
    have hzero : (S.push ω).measure (Ioc 0 s) = 0 := by
      apply measure_mono_null (t := {v | X v ω ≠ (if isLower then l else u)}) ?_ (ae_iff.mp hcontact)
      exact fun v hv => hAvoid v (hv.2.trans_lt hs)
    exact (Reflection.stieltjes_eq_of_measure_Ioc_zero (S.push ω) bot_le hzero).symm.trans (S.push_zero ω)
  have hclosed : IsClosed {s | S.push ω s = 0} :=
    isClosed_eq (S.push_continuous ω) continuous_const
  have hSub : Ico 0 (τ ω) ⊆ {s | S.push ω s = 0} := fun s hs => hz s hs.2
  have ht' : t ∈ closure (Ico 0 (τ ω)) := by
    rw [closure_Ico (Ne.symm hτ)]
    exact ⟨bot_le, ht⟩
  exact hclosed.closure_subset_iff.mpr hSub ht'

/-- The actual reflected path itself solves the original unreflected
equation up to the smaller interior exit. -/
theorem CompactScalarOneWallSolution.exists_unreflected_interior_prefix
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)
    {p q : ℝ} (hp : l ≤ p) (hq : q ≤ u) (T : ℝ≥0) :
    ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b
        (scalarInteriorExit (fun r ω => S.path ω r) p q T),
      U.path = (fun r ω => S.path ω r) := by
  let X : ℝ≥0 → Ω → ℝ := fun r ω => S.path ω r
  let τ := scalarInteriorExit X p q T
  obtain ⟨A, hX, hK⟩ := S.prefix_equation T
  have hle (ω) : τ ω ≤ compactScalarOneWallExit isLower l u X T ω := by
    apply yw_closed_exit_antitone_sensor (scalarInteriorSensor X p q) _ T ω
    intro t
    cases isLower
    · exact (min_le_left (X t ω - p) (q - X t ω)).trans (sub_le_sub_left hp (X t ω))
    · exact (min_le_right (X t ω - p) (q - X t ω)).trans (sub_le_sub_right hq (X t ω))
  let C := A.restrictPrefix τ (Eventually.of_forall hle)
  refine ⟨{
    path := A.path
    noise := A.noise
    drift := A.drift
    adapted := A.adapted
    continuous_path := A.continuous_path
    noise_adapted := A.noise_adapted
    noise_continuous := A.noise_continuous
    drift_adapted := A.drift_adapted
    drift_continuous := A.drift_continuous
    drift_integrable := A.drift_integrable
    noise_prefix := C.noise_prefix
    drift_prefix := C.drift_prefix
    integral_equation := ?_
  }, hX⟩
  filter_upwards [C.integral_equation, S.push_zero_on_interior_prefix hp hq T] with ω hE hK0 t ht
  have h := hE t ht
  change A.path t ω - A.path 0 ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), A.drift r.toNNReal ω) -
    (if isLower then A.push ω t else -A.push ω t) =
    continuousLocalIto hB ℱ hBa hind A.noise A.noise_adapted A.noise_continuous t ω at h
  rw [hK, hK0 t ht] at h
  cases isLower <;> simpa using h

/-- On the same Brownian basis, the reflected continuation agrees with any
original unreflected interior prefix started at the same strict interior
point. Both actual smaller exits agree. -/
theorem CompactScalarOneWallSolution.agrees_with_regular_interior_prefix
    {a : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x p q : ℝ} (hp : l ≤ p) (hq : q ≤ u) (hpx : p < x) (hxq : x < q)
    (hI : Icc p q ⊆ I) (T : ℝ≥0) (hT : 0 < T)
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower l u (fun _ => x))
    {cutoff : Ω → ℝ≥0}
    (U : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b cutoff)
    (hUc : ∀ ω, Continuous (U.path · ω))
    (hcut : ∀ ω, cutoff ω = scalarInteriorExit U.path p q T ω)
    (hU0 : U.path 0 =ᵐ[P] fun _ => x) :
    ∀ᵐ ω ∂P,
      scalarInteriorExit (fun r ω => S.path ω r) p q T ω = cutoff ω ∧
      ∀ t ≤ cutoff ω, S.path ω t = U.path t ω := by
  obtain ⟨A, hA⟩ := S.exists_unreflected_interior_prefix hp hq T
  have hAc (ω) : Continuous (A.path · ω) := by rw [hA]; exact (S.path ω).continuous
  have hAcut (ω) : scalarInteriorExit (fun r ω => S.path ω r) p q T ω =
      scalarInteriorExit A.path p q T ω := by rw [hA]
  have hA0 : A.path 0 =ᵐ[P] fun _ => x := by
    rw [hA]
    exact Eventually.of_forall S.initial
  have h := scalar_compact_exit_pathwise_unique_of_regular hB ℱ hBa hind R hpx hxq hI hT
    A U hAc hUc hAcut hcut hA0 hU0
  rw [hA] at h
  filter_upwards [h] with ω hω
  exact ⟨hω.1, fun t ht => hω.2 t (ht.trans hω.1.ge)⟩

end InterlacingDiffusions.Stochastic
