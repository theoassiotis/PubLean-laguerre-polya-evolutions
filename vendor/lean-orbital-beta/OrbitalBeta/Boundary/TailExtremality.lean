module

public import OrbitalBeta.Draft.Definitions
public import Mathlib.Probability.ConditionalProbability

/-! Conditioning backward-coherent laws on genuine tail events preserves coherence.
Definition 1.8 then implies tail triviality for extremal coherent laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace OrbitalBeta
open Draft

/-- The sigma algebra measurable at every tail level. -/
@[instance_reducible]
def arrayTailSigma : MeasurableSpace Array := ⨅ n : ℕ, tailSigma n

theorem measurableSet_arrayTailSigma_iff {A : Set Array} :
    @MeasurableSet Array arrayTailSigma A ↔
      ∀ n : ℕ, @MeasurableSet Array (tailSigma n) A :=
  MeasurableSpace.measurableSet_iInf

lemma tailSigma_le_array (n : ℕ) : tailSigma n ≤ (inferInstance : MeasurableSpace Array) := by
  apply iSup_le
  intro k
  exact (measurable_pi_apply k.val).comap_le

lemma arrayTailSigma_le_tailSigma (n : ℕ) : arrayTailSigma ≤ tailSigma n := iInf_le _ n

lemma arrayTailSigma_le_array : arrayTailSigma ≤ (inferInstance : MeasurableSpace Array) :=
  (arrayTailSigma_le_tailSigma 0).trans (tailSigma_le_array 0)

/-- The actual normalized restriction of M to an event of positive probability. -/
def tailConditionLaw (M : Law) (A : Set Array) (hA0 : (M : Measure Array) A ≠ 0) : Law :=
  letI : IsProbabilityMeasure (cond (M : Measure Array) A) := cond_isProbabilityMeasure hA0
  (cond (M : Measure Array) A).toProbabilityMeasure

@[simp] theorem tailConditionLaw_coe (M : Law) (A : Set Array)
    (hA0 : (M : Measure Array) A ≠ 0) :
    (tailConditionLaw M A hA0 : Measure Array) = cond (M : Measure Array) A := rfl

theorem coherent_tailConditionLaw {K : Links} {M : Law} (hM : Coherent K M)
    {A : Set Array} (hA : @MeasurableSet Array arrayTailSigma A)
    (hA0 : (M : Measure Array) A ≠ 0) : Coherent K (tailConditionLaw M A hA0) := by
  have hAstd : MeasurableSet A := arrayTailSigma_le_array A hA
  constructor
  · change ∀ᵐ a ∂cond (M : Measure Array) A, IsInterlacing a
    exact cond_absolutelyContinuous.ae_le hM.1
  · intro n E hE B hB
    have hAt : @MeasurableSet Array (tailSigma (n+1)) A :=
      arrayTailSigma_le_tailSigma (n+1) A hA
    have hEstd : MeasurableSet E := tailSigma_le_array (n+1) E hE
    have hbase := hM.2 n (A ∩ E) (hAt.inter hE) B hB
    change cond (M : Measure Array) A (E ∩ {a | a n ∈ B}) =
      ∫⁻ a in E, K n (a (n+1)) B ∂cond (M : Measure Array) A
    rw [cond_apply hAstd, ProbabilityTheory.cond, Measure.restrict_smul, lintegral_smul_measure,
      Measure.restrict_restrict hEstd]
    rw [← Set.inter_assoc, hbase, Set.inter_comm E A]
    rfl

theorem extremal_tail_zero_one {K : Links} {M : Law} (hM : Extremal K M)
    {A : Set Array} (hA : @MeasurableSet Array arrayTailSigma A) :
    (M : Measure Array) A = 0 ∨ (M : Measure Array) A = 1 := by
  have hAstd : MeasurableSet A := arrayTailSigma_le_array A hA
  by_contra h
  push Not at h
  have hA0 : (M : Measure Array) A ≠ 0 := h.1
  have hA1 : (M : Measure Array) A ≠ 1 := h.2
  have hAc0 : (M : Measure Array) Aᶜ ≠ 0 := by
    rwa [ne_eq, prob_compl_eq_zero_iff hAstd]
  let P : Law := tailConditionLaw M A hA0
  let Q : Law := tailConditionLaw M Aᶜ hAc0
  let r : ℝ := ((M : Measure Array) A).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  have hr1 : r < 1 := by
    have hlt : (M : Measure Array) A < 1 := lt_of_le_of_ne prob_le_one hA1
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt
  have hP : Coherent K P := coherent_tailConditionLaw hM.1 hA hA0
  have hQ : Coherent K Q := coherent_tailConditionLaw hM.1 hA.compl hAc0
  have hcoef : ENNReal.ofReal r = (M : Measure Array) A :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hcoefc : ENNReal.ofReal (1-r) = (M : Measure Array) Aᶜ := by
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one, hcoef]
    exact (prob_compl_eq_one_sub hAstd).symm
  have hsplit : (M : Measure Array) = ENNReal.ofReal r • (P : Measure Array) +
      ENNReal.ofReal (1-r) • (Q : Measure Array) := by
    apply Measure.ext
    intro S hS
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hcoef, hcoefc]
    exact (cond_add_cond_compl_eq (t := S) hAstd (M : Measure Array)).symm.trans (by
      dsimp [P, Q, tailConditionLaw]
      ring)
  have hPM : P = M := (hM.2 P Q r hP hQ hr0 hr1 hsplit).1
  have hPA : (P : Measure Array) A = 1 := by
    change cond (M : Measure Array) A A = 1
    rw [cond_apply hAstd, inter_self, ENNReal.inv_mul_cancel hA0 (measure_ne_top _ _)]
  exact hA1 ((congrArg (fun L : Law => (L : Measure Array) A) hPM).symm.trans hPA)

end OrbitalBeta
