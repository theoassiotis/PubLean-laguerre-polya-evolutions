module

public import GLNSpde.Finite.CompactContainment
public import GLNSpde.Finite.ClosedLogContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Enhanced compact containment holds for the actual tied-positive
entry laws by the open-event inequality for their strict weak limits. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology

namespace GLNSpde

open Draft

variable {n : ℕ}

/-- The paper's finite row embedded into the positive boundary, with
one `1/n` scaling and the actual normalized trace. -/
def glFiniteEnhancedRow (x : WPlus n) : UpsilonPlus :=
  finitePositiveState ⟨scaledRow x.val, scaledRow_antitone x, scaledRow_nonneg x⟩

theorem continuous_glFiniteEnhancedRow : Continuous (glFiniteEnhancedRow (n := n)) := by
  apply Continuous.subtype_mk
  have h (i : Fin n) : Continuous (fun x : WPlus n => scaledRow x.val i) :=
    ((continuous_apply i).comp continuous_subtype_val).div_const _
  have hz : Continuous (fun x : WPlus n => zeroPad (scaledRow x.val)) := by
    apply continuous_pi
    intro i
    by_cases hi : i < n
    · simpa only [zeroPad, dite_eq_left hi] using h ⟨i, hi⟩
    · simpa only [zeroPad, dite_eq_right hi] using (continuous_const : Continuous (fun _ : WPlus n => (0 : ℝ)))
  exact hz.prodMk (continuous_finsetSum _ fun i _ => h i)

/-- One actual compact set controls all finite positive entry laws,
including repeated positive starts, with the original normalized trace
bound. This does not need a coordinate SDE at the tied start. -/
theorem positiveFiniteEntryPathLaw_compactContainment (θ : ℝ) (T : Time) {a : ℝ} (ha : 0 < a) :
    ∃ K : Set UpsilonPlus, IsCompact K ∧
      ∀ (n : ℕ) (x : PositiveFiniteRow n),
        a * (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n))).real
          {p | ∃ t ≤ T, glFiniteEnhancedRow (p t) ∉ K} ≤ ∑ i, scaledRow x.val.val i := by
  obtain ⟨K, hK, hb⟩ := finiteGL_compactContainment θ T ha
  refine ⟨K, hK, ?_⟩
  intro n x
  let A : Set (Path (WPlus n)) := {p | ∃ t ≤ T, glFiniteEnhancedRow (p t) ∉ K}
  have hA : IsOpen A := by
    have he : A = ⋃ t : Iic T, (fun p : Path (WPlus n) => glFiniteEnhancedRow (p t.val)) ⁻¹' Kᶜ := by
      ext p
      simp only [A, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_compl_iff, Subtype.exists, mem_Iic]
      exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h⟩⟩
    rw [he]
    exact isOpen_iUnion fun t => hK.isClosed.isOpen_compl.preimage
      (continuous_glFiniteEnhancedRow.comp (continuous_eval_const t.val))
  let z := positiveFiniteRowLog x
  let q (k : ℕ) := strictLogRowApprox z.val z.property k
  let xk (k : ℕ) : WPlus n := (expReverseRow (q k)).val
  let μk (k : ℕ) := strictCanonicalPhysicalLaw θ (q k)
  have hxk : Tendsto xk atTop (𝓝 x.val) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have h := (tendsto_pi_nhds.mp (strictLogRowApprox_tendsto z.val z.property)) i.rev
    simpa only [xk, z, q, expReverseRow, positiveFiniteRowLog, Fin.rev_rev, Real.exp_log (x.property i),
      Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp h
  have hm : Continuous (fun y : WPlus n => ∑ i, scaledRow y.val i) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).div_const _
  have hlim : Tendsto (fun k => ENNReal.ofReal ((∑ i, scaledRow (xk k).val i) / a)) atTop
      (𝓝 (ENNReal.ofReal ((∑ i, scaledRow x.val.val i) / a))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hm.continuousAt.tendsto.comp hxk).div_const a)
  have hkn (k : ℕ) : (μk k : Measure (Path (WPlus n))) A ≤
      ENNReal.ofReal ((∑ i, scaledRow (xk k).val i) / a) := by
    have h := hb n (μk k) (xk k) (strictCanonicalPhysicalLaw_start θ (q k))
      (strictCanonicalPhysicalLaw_solvesSDE_proved θ (q k))
    have hr : (μk k : Measure (Path (WPlus n))).real A ≤ (∑ i, scaledRow (xk k).val i) / a :=
      (le_div_iff₀ ha).mpr (by simpa only [A, glFiniteEnhancedRow, mul_comm a] using h)
    have he := ENNReal.ofReal_le_ofReal hr
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  have h := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (strictLogRowApprox_positivePathLaw_tendsto θ z.val z.property) hA).trans
      ((Filter.liminf_le_liminf (Eventually.of_forall hkn)).trans_eq hlim.liminf_eq)
  have hn : 0 ≤ (∑ i, scaledRow x.val.val i) / a :=
    div_nonneg (Finset.sum_nonneg fun i _ => scaledRow_nonneg x.val i) ha.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [← measureReal_def, ENNReal.toReal_ofReal hn] at hreal
  simpa only [A, positiveFiniteEntryPathLaw, mul_comm a] using (le_div_iff₀ ha).mp hreal

end GLNSpde
