module

public import MatrixBougerol.MultiplicativeReversalIto
public import MatrixBougerol.OrdinaryTimeReversal

/-! Ordinary drift substitution for the actual matrix reversal. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MultiplicativeRestartShift MatrixBougerol.OrdinaryTimeReversal

namespace MatrixBougerol.MultiplicativeReversalIto

lemma integral_reverse_increment (K : ℝ≥0 → ℝ) (hK : Continuous K)
    (T u : ℝ≥0) (hu : u ≤ T) :
    (∫ v in Ioc (0:ℝ) (T:ℝ), K v.toNNReal) -
      (∫ v in Ioc (0:ℝ) ((T-u:ℝ≥0):ℝ), K v.toNNReal) =
      ∫ v in Ioc (0:ℝ) (u:ℝ), K (T-v.toNNReal) := by
  have ht : T-u+u = T := tsub_add_cancel_of_le hu
  have hs := integral_timeShift K hK (T-u) u
  rw [ht] at hs
  rw [hs, ← integral_reverse_nnreal (fun v => K ((T-u)+v)) u]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hvu : v.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr hv.2
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_sub hu, NNReal.coe_sub hvu,
    NNReal.coe_sub (hvu.trans hu)]
  ring

variable {Ω d : Type*} [Fintype d] [DecidableEq d] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype d] [DecidableEq d] [IsProbabilityMeasure P] in
lemma matrixTimeIntegral_continuous (a : ℝ≥0 → Ω → Matrix d d ℂ)
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixTimeIntegral a t ω) := by
  filter_upwards [hac] with ω hc
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hr := timeIntegralPrimitive_continuous (fun t : ℝ => matrixEntryCoordinate a false i j t.toNNReal ω) (fun s t => (((continuous_entry false i j).comp hc).comp continuous_real_toNNReal).intervalIntegrable s t)
  have hi := timeIntegralPrimitive_continuous (fun t : ℝ => matrixEntryCoordinate a true i j t.toNNReal ω) (fun s t => (((continuous_entry true i j).comp hc).comp continuous_real_toNNReal).intervalIntegrable s t)
  convert (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul (continuous_const : Continuous (fun _ : ℝ≥0 => Complex.I))) using 1
  funext t
  apply Complex.ext <;> simp [matrixTimeIntegral, asComplexMatrix, timeIntegralPrimitive]

omit [DecidableEq d] [IsProbabilityMeasure P] in
/-- Ordinary drift substitution, uniformly over the fixed prefix. The random
matrix multiplier requires no moment or amplitude hypothesis. -/
lemma reverse_drift_increment (ν : ℝ) (C : Ω → Matrix d d ℂ)
    (M : ℝ≥0 → Ω → Matrix d d ℂ) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ u ≤ T,
      C ω*(matrixTimeIntegral (fun t ω => ν • M t ω) T ω -
        matrixTimeIntegral (fun t ω => ν • M t ω) (T-u) ω) =
      -matrixTimeIntegral (fun t ω => (-ν) • reverseProcess C M T t ω) u ω := by
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => ν • M t ω) := hMc.mono fun _ hc => hc.const_smul ν
  filter_upwards [hMc, matrixTimeIntegral_initial_left C (fun t ω => ν • M t ω) hac] with ω hc hp
  intro u hu
  rw [mul_sub, ← hp T, ← hp (T-u)]
  apply Matrix.ext
  intro i j
  have he (r : Bool) :
      entry r i j (matrixTimeIntegral (fun t ω => C ω*(ν • M t ω)) T ω -
        matrixTimeIntegral (fun t ω => C ω*(ν • M t ω)) (T-u) ω) =
      entry r i j (-matrixTimeIntegral (fun t ω => (-ν) • reverseProcess C M T t ω) u ω) := by
    have h := integral_reverse_increment
      (fun t => entry r i j (C ω*(ν • M t ω)))
      ((continuous_entry r i j).comp (continuous_const.mul (hc.const_smul ν))) T u hu
    cases r <;>
      simpa only [matrixTimeIntegral, asComplexMatrix, entry, matrixEntryCoordinate,
        complexCoordinate, Bool.false_eq_true, ↓reduceIte, reverseProcess,
        MultiplicativeReversalMesh.reverseMatrix, Matrix.mul_smul, neg_smul,
        Matrix.neg_apply, Complex.neg_re, Complex.neg_im, integral_neg, neg_neg,
        Matrix.sub_apply, Complex.sub_re, Complex.sub_im] using h
  exact Complex.ext (he false) (he true)

end MatrixBougerol.MultiplicativeReversalIto
