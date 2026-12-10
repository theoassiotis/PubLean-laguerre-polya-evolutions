module

public import HuaPickrell.DualGenerator
public import HuaPickrell.FiniteInvariant
public import HuaPickrell.Prerequisites
public import HuaPickrell.VandermondeGenerator
import InterlacingDiffusions.BrownianLink
import Mathlib.Tactic

/-! Exact Haar-fibre normalization used in the proof of Theorem 5.1.
The box integral is reused from the bundled InterlacingDiffusions library. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace HuaPickrell

variable {n : ℕ}

theorem dualSpeed_pos (s : ℂ) (n : ℕ) (x : ℝ) : 0 < dualSpeed s n x :=
  mul_pos (Real.rpow_pos_of_pos (a_pos x) _) (Real.exp_pos _)

noncomputable def dualParticleWeight (s : ℂ) (y : Chamber n) : ℝ :=
  ∏ i : Fin n, dualEigenfunction s n (y.val i)

theorem dualParticleWeight_pos (s : ℂ) (y : Chamber n) : 0 < dualParticleWeight s y := by
  unfold dualParticleWeight
  exact Finset.prod_pos fun i _ => dualEigenfunction_pos s n (y.val i)

theorem dualParticleWeight_mul_dualSpeed (s : ℂ) (y : Chamber n) :
    dualParticleWeight s y * (∏ i : Fin n, dualSpeed s (n + 1) (y.val i)) = 1 := by
  unfold dualParticleWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (dualSpeed_pos s (n + 1) (y.val i)).ne'

/-- The lower-level weight applied to the raw dual intertwiner. -/
noncomputable def dualVandermondeWeight (s : ℂ) (y : Chamber n) : ℝ :=
  vandermonde y.val * dualParticleWeight s y

theorem weightedLinkDensity_mul_dualVandermondeWeight (s : ℂ)
    (x : Chamber (n + 1)) (y : Chamber n) :
    weightedLinkDensity s x y * dualVandermondeWeight s y =
      Set.indicator {z : Chamber n | Interlaces x z} (fun z => vandermonde z.val) y := by
  classical
  by_cases h : Interlaces x y
  · rw [Set.indicator_of_mem h, weightedLinkDensity, ite_eq_left h, dualVandermondeWeight]
    calc
      _ = vandermonde y.val *
          (dualParticleWeight s y * ∏ i : Fin n, dualSpeed s (n + 1) (y.val i)) := by ring
      _ = _ := by rw [dualParticleWeight_mul_dualSpeed, mul_one]
  · rw [Set.indicator_of_notMem h, weightedLinkDensity, ite_eq_right h, zero_mul]

theorem measurableSet_interlaces (x : Chamber (n + 1)) :
    MeasurableSet {y : Chamber n | Interlaces x y} := by
  have h : {y : Chamber n | Interlaces x y} =
      (Subtype.val : Chamber n → Fin n → ℝ) ⁻¹' InterlacingDiffusions.fibre x.val := by
    ext y
    exact InterlacingDiffusions.mem_fibre_iff.symm
  rw [h]
  exact (InterlacingDiffusions.measurableSet_fibre x.val).preimage
    (measurableEmbedding_chamber_val n).measurable

private theorem image_interlaces_eq_fibre (x : Chamber (n + 1)) :
    (Subtype.val : Chamber n → Fin n → ℝ) '' {y : Chamber n | Interlaces x y} =
      InterlacingDiffusions.fibre x.val := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact InterlacingDiffusions.mem_fibre_iff.mpr hv
  · intro hy
    exact ⟨⟨y, InterlacingDiffusions.monotone_of_mem_fibre x.property hy⟩,
      InterlacingDiffusions.mem_fibre_iff.mp hy, rfl⟩

/-- For the strictly ordered upper start, the normalized fibre constant is the
upper Vandermonde divided by the factorial of the lower dimension. -/
theorem lintegral_vandermonde_interlaces (x : Chamber (n + 1)) (hx : Strict x) :
    (∫⁻ y in {y : Chamber n | Interlaces x y}, ENNReal.ofReal (vandermonde y.val)
        ∂chamberVolume n) =
      ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) := by
  calc
    _ = ∫⁻ y in (Subtype.val : Chamber n → Fin n → ℝ) '' {y : Chamber n | Interlaces x y},
        ENNReal.ofReal (vandermonde y) ∂(volume : Measure (Fin n → ℝ)) :=
      setLIntegral_subtype (chamber_measurable n) _ (fun y => ENNReal.ofReal (vandermonde y))
    _ = _ := by
      rw [image_interlaces_eq_fibre x]
      have h := InterlacingDiffusions.weightedNormalizer_brownian x.val hx
      simpa only [InterlacingDiffusions.weightedNormalizer, Finset.prod_const_one, one_mul,
        InterlacingDiffusions.vandermonde, vandermonde_eq_det] using h

theorem weightedLink_normalizer (s : ℂ) (x : Chamber (n + 1)) (hx : Strict x) :
    (∫⁻ y, ENNReal.ofReal (weightedLinkDensity s x y * dualVandermondeWeight s y)
        ∂chamberVolume n) =
      ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) := by
  calc
    _ = ∫⁻ y, Set.indicator {z : Chamber n | Interlaces x z}
        (fun z => ENNReal.ofReal (vandermonde z.val)) y ∂chamberVolume n := by
      apply lintegral_congr
      intro y
      rw [weightedLinkDensity_mul_dualVandermondeWeight]
      by_cases hy : Interlaces x y
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
    _ = _ := by
      rw [lintegral_indicator (measurableSet_interlaces x), lintegral_vandermonde_interlaces x hx]

end HuaPickrell
