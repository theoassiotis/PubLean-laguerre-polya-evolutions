module

public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyData
public import InterlacingDiffusions.Stochastic.RegulatorAdapted
import Mathlib.Tactic

/-! Actual geometry for the artificial-wall family, including zero artificial
push through first contact. Endpoint vanishing uses continuity of the actual
increasing push and its actual Stieltjes measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma oneWallNormCap_ge_one (M : ℝ≥0) (n : ℕ) : 1 ≤ oneWallNormCap M n := by
  simp only [oneWallNormCap]
  linarith [M.coe_nonneg, (show (0 : ℝ≥0) ≤ n from zero_le)]

lemma oneWallNormCap_ge_initial (M : ℝ≥0) (n : ℕ) : M ≤ oneWallNormCap M n := by
  simp only [oneWallNormCap]
  linarith [M.coe_nonneg, (show (0 : ℝ≥0) ≤ n from zero_le)]

lemma oneWallArtificialUpper_gt_cap (M : ℝ≥0) (n : ℕ) :
    oneWallNormCap M n < oneWallArtificialUpper M n := by
  have hp : (1 : ℝ≥0) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ oneWallNormCap M n + M + 2 from zero_le)
  rw [mul_one] at hh
  dsimp only [oneWallArtificialUpper]
  linarith [M.coe_nonneg]

lemma oneWallAuxUpper_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (l : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) :
    Adapted ℱ (fun t ω => oneWallAuxUpper l ω t) := by
  intro t
  exact (hl t).add measurable_const

lemma oneWallAuxUpper_initial_geometry {Ω : Type*} (l : Ω → C(ℝ≥0, ℝ))
    (M : ℝ≥0) (hb : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) :
    (∀ ω, l ω 0 < oneWallAuxUpper l ω 0) ∧
    (∀ ω, ‖l ω 0‖ + ‖oneWallAuxUpper l ω 0‖ ≤ ((2 * M + 1 : ℝ≥0) : ℝ)) := by
  constructor
  · intro ω
    change l ω 0 < l ω 0 + 1
    linarith
  · intro ω
    have hh := norm_add_le (l ω 0) (1 : ℝ)
    change ‖l ω 0‖ + ‖l ω 0 + 1‖ ≤ ((2 * M + 1 : ℝ≥0) : ℝ)
    norm_num at hh ⊢
    have hm : |l ω 0| ≤ (M : ℝ) := by simpa only [Real.norm_eq_abs] using hb ω
    linarith [hm]

lemma oneWallWallClock_frozen_bound {Ω : Type*} (l : Ω → C(ℝ≥0, ℝ))
    (M : ℝ≥0) (hb : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    ‖Reflection.stoppedContinuous (l ω) (oneWallWallClock l M n ω) t‖ ≤
      (oneWallNormCap M n : ℝ) := by
  obtain ⟨hgap, hinit⟩ := oneWallAuxUpper_initial_geometry l M hb
  have h := (ywLifetimeClock_stopped_geometry l (oneWallAuxUpper l) (2*M+1) hgap hinit n).2 ω t
  change ‖Reflection.stoppedContinuous (l ω) (oneWallWallClock l M n ω) t‖ + _ ≤ _ at h
  have hnon := norm_nonneg (Reflection.stoppedContinuous (oneWallAuxUpper l ω) (oneWallWallClock l M n ω) t)
  simpa only [oneWallNormCap, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one] using (le_trans (le_add_of_nonneg_right hnon) h)

end InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Reflection

/-- The actual upper push is still zero at first contact. This includes the
endpoint, whose singleton has zero actual Stieltjes measure by continuity. -/
theorem TwoWallSolution.upperPush_zero_through_first_hit {z l : C(ℝ≥0, ℝ)}
    (R : ℝ) (S : TwoWallSolution z l (ContinuousMap.const ℝ≥0 R)) (T t : ℝ≥0)
    (ht : t ≤ boundedClosedExitTime (fun s (_ : Unit) => R - S.path s) T ()) :
    S.upperPush t = 0 := by
  have hsingle : S.upperPush.measure {t} = 0 := by
    rw [StieltjesFunction.measure_singleton,
      (S.continuous_upper.continuousAt.continuousWithinAt).leftLim_eq]
    simp
  have hnull : S.upperPush.measure (Ioc 0 t) = 0 := by
    apply measure_mono_null (t := {s | S.path s < R} ∪ {t}) ?_
      (measure_union_null S.upper_contact hsingle)
    intro s hs
    by_cases hst : s = t
    · exact Or.inr (mem_singleton_iff.mpr hst)
    · apply Or.inl
      have hb := boundedClosedExitTime_before (fun r (_ : Unit) => R - S.path r) T () s
        ((lt_of_le_of_ne hs.2 hst).trans_le ht)
      change S.path s < R
      linarith
  have hzero := stieltjes_eq_of_measure_Ioc_zero S.upperPush (show 0 ≤ t from zero_le) hnull
  simpa only [S.upper_zero] using hzero.symm

end InterlacingDiffusions.Reflection
