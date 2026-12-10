module

public import GLNSpde.Entire.PositiveCanonical
public import GLNSpde.Entire.PositiveApproximation
public import GLNSpde.Finite.PositiveEntryContainment
public import GLNSpde.Finite.ClosedOrbitalLink
public import OrbitalBeta.Foundations.Omega

/-! Positive enhanced initial data as the exact signed O–V boundary data.
This is the carrier and topology bridge for the consistent-process construction
in arXiv:2408.00717v2 §2 and Proposition 2.4 of arXiv:2605.06429v1. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace GLNSpde
open Draft
open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Positive O–V data: no negative particles or Gaussian part; the trace is
exactly the enhanced mass, including any excess over the particle sum. -/
def positiveOrbitalParameter (v : UpsilonPlus) : Omega where
  alphaPlus := v.val.1
  alphaMinus := fun _ => 0
  gamma1 := v.val.2
  gamma2 := 0
  plus_nonneg := v.property.1.2
  minus_nonneg := fun _ => le_rfl
  plus_antitone := v.property.1.1
  minus_antitone := fun _ _ _ => le_rfl
  plus_sq_summable := positiveState_square_summable v
  minus_sq_summable := by simp
  gamma2_nonneg := le_rfl

@[simp] theorem positiveOrbitalParameter_delta (v : UpsilonPlus) :
    (positiveOrbitalParameter v).delta = ∑' i, (v.val.1 i)^2 := by
  simp [Omega.delta, positiveOrbitalParameter]

theorem continuous_positiveOrbitalParameter : Continuous positiveOrbitalParameter := by
  apply continuous_induced_rng.mpr
  change Continuous (fun v : UpsilonPlus =>
    (v.val.1, (fun _ : ℕ => (0 : ℝ)), v.val.2, (positiveOrbitalParameter v).delta))
  simp_rw [positiveOrbitalParameter_delta]
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.prodMk ((continuous_snd.comp continuous_subtype_val).prodMk continuous_positiveSquareMass))

theorem positiveOrbitalParameter_injective : Function.Injective positiveOrbitalParameter := by
  intro v w h
  apply Subtype.ext
  exact Prod.ext (congrArg Omega.alphaPlus h) (congrArg Omega.gamma1 h)

/-- The delta chart recovers exactly the enhanced positive topology. -/
theorem isEmbedding_positiveOrbitalParameter : Topology.IsEmbedding positiveOrbitalParameter := by
  exact Topology.IsEmbedding.of_comp continuous_positiveOrbitalParameter
    (continuous_alphaPlus.prodMk continuous_gamma1) Topology.IsEmbedding.subtypeVal

private theorem orbital_deltaAt_eq_squareMass (a : (n : ℕ) → WPlus (n+1)) (n : ℕ) :
    deltaAt (fun k => glOrbitalRow (a k)) n =
      ∑' i, ((glFiniteEnhancedRow (a n)).val.1 i)^2 := by
  change (∑ j : Fin (n+1), ((a n).val j / (n+1 : ℕ))^2) =
    ∑' i, (zeroPad (scaledRow (a n).val) i)^2
  rw [tsum_eq_sum (s := Finset.range (n+1)), ← Fin.sum_univ_eq_sum_range]
  · apply Finset.sum_congr rfl
    intro i _
    rw [zeroPad, dite_eq_left i.isLt]
    rfl
  · intro i hi
    rw [zeroPad, dite_eq_right (fun h => hi (Finset.mem_range.mpr h)), zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The paper's coordinate-plus-mass convergence implies all four O–V
convergences, with exactly one rank normalization and zero Gaussian excess. -/
theorem positiveEnhanced_ovLimit (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    OVLimit (fun n => glOrbitalRow (a n)) (positiveOrbitalParameter v) := by
  have hs : Tendsto (fun n => glFiniteEnhancedRow (a n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hi := (((continuous_apply i).comp continuous_fst).tendsto v.val).comp ha
    apply hi.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    simp only [Function.comp_def, alphaPlusAt, glOrbitalRow, positiveEmbedding, zeroPad,
      scaledRow, dite_eq_left (Nat.lt_succ_of_le hn), max_eq_left ((a n).property.2 _)]
  · intro i
    have he (n : ℕ) : alphaMinusAt (fun k => glOrbitalRow (a k)) n i = 0 := by
      unfold alphaMinusAt
      split
      · change max (-(a n).val _) 0 / _ = 0
        rw [max_eq_right (neg_nonpos.mpr ((a n).property.2 _)), zero_div]
      · rfl
    simpa only [he, positiveOrbitalParameter] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · change Tendsto (fun n => gamma1At (fun k => glOrbitalRow (a k)) n) atTop (𝓝 v.val.2)
    simpa only [Function.comp_def, positiveOrbitalParameter, positiveEmbedding, gamma1At,
      rowSum, glOrbitalRow, scaledRow, Finset.sum_div] using
      ((continuous_snd.tendsto v.val).comp ha)
  · change Tendsto (fun n => deltaAt (fun k => glOrbitalRow (a k)) n) atTop
      (𝓝 (positiveOrbitalParameter v).delta)
    simp_rw [orbital_deltaAt_eq_squareMass, positiveOrbitalParameter_delta]
    exact (continuous_positiveSquareMass.tendsto v).comp hs

theorem positiveApproximation_ovLimit (v : UpsilonPlus) :
    OVLimit (fun n => glOrbitalRow (positiveApproximation v n)) (positiveOrbitalParameter v) :=
  positiveEnhanced_ovLimit _ v (tendsto_positiveApproximation v)

end GLNSpde
