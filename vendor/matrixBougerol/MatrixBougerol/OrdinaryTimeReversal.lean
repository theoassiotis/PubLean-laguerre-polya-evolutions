module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! # Ordinary finite-horizon time reversal

These are Lebesgue-time substitution identities, with no stochastic-integral
or filtration assertion. The pure identity works in any real normed space.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal
open LaguerreGeneral.Internal

namespace MatrixBougerol.OrdinaryTimeReversal

lemma integral_reverse_toNNReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ≥0 → E) (T : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ) (T : ℝ), K ((T : ℝ) - u).toNNReal) =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), K u.toNNReal := by
  rw [← intervalIntegral.integral_of_le T.coe_nonneg,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => K u.toNNReal) (T : ℝ)]
  simp only [sub_self, sub_zero]
  exact intervalIntegral.integral_of_le T.coe_nonneg

lemma integral_reverse_nnreal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ≥0 → E) (T : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ) (T : ℝ), K (T - u.toNNReal)) =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), K u.toNNReal := by
  apply Eq.trans _ (integral_reverse_toNNReal K T)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hu.2),
    Real.coe_toNNReal u hu.1.le, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]

lemma adaptedTimePrimitive_reverse_path {Ω : Type*} (K : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hK : Continuous (fun t => K t ω)) (T : ℝ≥0) :
    adaptedTimePrimitive (fun t ω => K (T - t) ω) T ω = adaptedTimePrimitive K T ω := by
  have hrev : Continuous (fun t : ℝ≥0 => K (T - t) ω) :=
    hK.comp (continuous_const.sub continuous_id)
  rw [adaptedTimePrimitive_eq_integral _ ω hrev T,
    adaptedTimePrimitive_eq_integral K ω hK T]
  exact integral_reverse_nnreal (fun t => K t ω) T

lemma adaptedTimePrimitive_reverse_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : ℝ≥0 → Ω → ℝ)
    (hK : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T, adaptedTimePrimitive (fun t ω => K (T - t) ω) T ω =
      adaptedTimePrimitive K T ω := by
  exact hK.mono fun ω hω T => adaptedTimePrimitive_reverse_path K ω hω T

end MatrixBougerol.OrdinaryTimeReversal
