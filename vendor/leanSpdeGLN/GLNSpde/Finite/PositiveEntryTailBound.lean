module

public import GLNSpde.Finite.ZeroTailMaximal
public import GLNSpde.Finite.ClosedLogContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The discounted tail estimate passes to the actual tied-positive entry
law by strict-start weak path convergence and Portmanteau. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology

namespace GLNSpde

open Draft

private theorem continuous_glTailMass {n : ℕ} (k : ℕ) :
    Continuous (fun x : WPlus n => glTailMass k x.val) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

/-- The strict-level discounted tail maximal estimate for the constructed
positive entry law, with arbitrary ties in its initial row. -/
theorem closedPositivePathProbability_discountedTailMass_gt (θ : ℝ) {n : ℕ}
    (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) (T : Time) {b : ℝ} (hb : 0 < b) :
    (closedPositivePathProbability θ a ha : Measure (Path (WPlus n))).real
      {p | b < prefixNorm T (glDiscountedTailMass θ k p)} ≤
        glTailMass k (closedExpReverseRow ⟨a, ha⟩).val / b := by
  let x (m : ℕ) : WPlus n := (expReverseRow (strictLogRowApprox a ha m)).val
  let μ (m : ℕ) := strictCanonicalPhysicalLaw θ (strictLogRowApprox a ha m)
  let G : Set (Path (WPlus n)) := {p | b < prefixNorm T (glDiscountedTailMass θ k p)}
  have hG : IsOpen G := isOpen_lt continuous_const
    ((continuous_prefixNorm T).comp (continuous_glDiscountedTailMass θ n k))
  have hx : Tendsto x atTop (𝓝 (closedExpReverseRow ⟨a, ha⟩)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp (strictLogRowApprox_tendsto a ha)) i.rev)
  have hmass : Tendsto (fun m => glTailMass k (x m).val) atTop
      (𝓝 (glTailMass k (closedExpReverseRow ⟨a, ha⟩).val)) :=
    (continuous_glTailMass k).continuousAt.tendsto.comp hx
  have hR : Tendsto (fun m => ENNReal.ofReal (glTailMass k (x m).val / b)) atTop
      (𝓝 (ENNReal.ofReal (glTailMass k (closedExpReverseRow ⟨a, ha⟩).val / b))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hmass.div_const b)
  have hbound (m : ℕ) : (μ m : Measure (Path (WPlus n))) G ≤
      ENNReal.ofReal (glTailMass k (x m).val / b) := by
    have hmax := finiteGL_discountedTailMass_maximal_le θ (μ m) (x m)
      (strictCanonicalPhysicalLaw_start θ (strictLogRowApprox a ha m))
      (strictCanonicalPhysicalLaw_solvesSDE_proved θ (strictLogRowApprox a ha m)) k T hb
    have hsubset : G ⊆ {p | b ≤ prefixNorm T (glDiscountedTailMass θ k p)} :=
      fun p h => le_of_lt (show b < prefixNorm T (glDiscountedTailMass θ k p) from h)
    have hreal := (measureReal_mono hsubset).trans hmax
    have he := ENNReal.ofReal_le_ofReal hreal
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (strictLogRowApprox_positivePathLaw_tendsto θ a ha) hG
  have hmeasure : (closedPositivePathProbability θ a ha : Measure (Path (WPlus n))) G ≤
      ENNReal.ofReal (glTailMass k (closedExpReverseRow ⟨a, ha⟩).val / b) :=
    hport.trans ((Filter.liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hR.liminf_eq)
  have hnonneg : 0 ≤ glTailMass k (closedExpReverseRow ⟨a, ha⟩).val / b :=
    div_nonneg (glTailMass_nonneg k _) hb.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  simpa only [measureReal_def, ENNReal.toReal_ofReal hnonneg] using hreal

/-- The same maximal bound for the closed non-strict threshold follows
by increasing positive thresholds up to the requested one. -/
theorem closedPositivePathProbability_discountedTailMass_maximal (θ : ℝ) {n : ℕ}
    (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) (T : Time) {b : ℝ} (hb : 0 < b) :
    (closedPositivePathProbability θ a ha : Measure (Path (WPlus n))).real
      {p | b ≤ prefixNorm T (glDiscountedTailMass θ k p)} ≤
        glTailMass k (closedExpReverseRow ⟨a, ha⟩).val / b := by
  let μ := closedPositivePathProbability θ a ha
  let c := glTailMass k (closedExpReverseRow ⟨a, ha⟩).val
  let d (m : ℕ) : ℝ := b - 1 / ((m : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 b) := by
    simpa only [d, sub_zero] using
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hquot : Tendsto (fun m => c / d m) atTop (𝓝 (c / b)) :=
    tendsto_const_nhds.div hd hb.ne'
  apply ge_of_tendsto hquot
  filter_upwards [hd.eventually (Ioi_mem_nhds hb)] with m hm
  have hdb : d m < b := sub_lt_self _ (one_div_pos.mpr (by positivity))
  have hsubset : {p : Path (WPlus n) | b ≤ prefixNorm T (glDiscountedTailMass θ k p)} ⊆
      {p | d m < prefixNorm T (glDiscountedTailMass θ k p)} :=
    fun p h => hdb.trans_le (show b ≤ prefixNorm T (glDiscountedTailMass θ k p) from h)
  exact (measureReal_mono hsubset).trans
    (closedPositivePathProbability_discountedTailMass_gt θ a ha k T hm)

/-- Quantitative tail control for the actual positive finite entry law.
It uses its proved strict-start weak limit and assumes no tied-start SDE. -/
theorem positiveFiniteEntryPathLaw_discountedTailMass_maximal (θ : ℝ) {n : ℕ}
    (x : PositiveFiniteRow n) (k : ℕ) (T : Time) {b : ℝ} (hb : 0 < b) :
    (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n))).real
      {p | b ≤ prefixNorm T (glDiscountedTailMass θ k p)} ≤ glTailMass k x.val.val / b := by
  have h := closedPositivePathProbability_discountedTailMass_maximal θ
    (positiveFiniteRowLog x).val (positiveFiniteRowLog x).property k T hb
  change (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n))).real
    {p | b ≤ prefixNorm T (glDiscountedTailMass θ k p)} ≤
      glTailMass k (closedExpReverseRow (positiveFiniteRowLog x)).val / b at h
  simpa only [closedExpReverseRow_positiveFiniteRowLog] using h

end GLNSpde
