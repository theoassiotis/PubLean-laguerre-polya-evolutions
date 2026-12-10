module

public import InterlacingDiffusions.Stochastic.CompactExitMoments
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountPoisson
import Mathlib.Tactic

/-! Early actual exit tails, obtained from displacement moments and the proved
physical endpoint trace. No pointwise density estimate is inferred. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarStoppedMoments
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- The exact stopped state at an early physical exit is at least the initial
boundary distance away; the strict cap restriction prevents counting cap expiry
as a physical exit. -/
lemma early_exit_displacement (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (t : ℝ≥0) (ht : t<T) (ω : Ω)
    (hτ : scalarInteriorExit S.path l u T ω≤t) :
    min (x-l) (u-x) ≤ |S.compactStoppedPath t ω-x| := by
  unfold compactStoppedPath
  rw [min_eq_right hτ]
  rcases S.exit_endpoint_of_lt_cap hT hlx hxu ω (hτ.trans_lt ht) with hL | hU
  · rw [hL, abs_of_nonpos (by linarith : l-x≤0)]
    simpa only [neg_sub] using (min_le_left (x-l) (u-x))
  · rw [hU, abs_of_nonneg (by linarith : 0≤u-x)]
    exact min_le_right _ _

/-- Early compact-exit probabilities are O(t^m) for every integer m. Numerical
bounds are derived from continuity on the compact interval. -/
theorem exists_compact_exit_moment_tails (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (ha : ∀z∈Icc l u,0≤a z) :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀m t, t<T →
      (min (x-l) (u-x))^(2*m) * P.real {ω | scalarInteriorExit S.path l u T ω≤t} ≤
        K m*(t:ℝ)^m := by
  obtain ⟨K,hK,hbounds⟩ := S.exists_compact_moment_bounds C hC hT hlx hxu hac hbc ha
  refine ⟨K,hK,?_⟩
  intro m t ht
  have hδ : 0<min (x-l) (u-x) := lt_min (sub_pos.mpr hlx) (sub_pos.mpr hxu)
  have h := (hbounds m t ht.le).2 (min (x-l) (u-x)) hδ
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω =>
    S.early_exit_displacement hT hlx hxu t ht ω hω)) (by positivity)).trans h

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
