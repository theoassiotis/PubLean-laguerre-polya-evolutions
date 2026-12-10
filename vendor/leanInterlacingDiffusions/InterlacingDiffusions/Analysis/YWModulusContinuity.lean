module

public import InterlacingDiffusions.Analysis.YWModulusEnvelope

/-! The source observation that (YW) implies continuity of the noise
coefficient, without assuming continuity of the modulus. Source:
Assiotis--O'Connell--Warren, arXiv:1607.07182v3, Appendix 5.1,
lines6374--6376 of the pinned source extract. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis
namespace YWModulusData

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
include hρ

/-- The reciprocal divergence rules out a positive lower bound for ρ near0.
No continuity of ρ is required. -/
lemma exists_small_value {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ρ δ < ε := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, ha1, hlarge⟩ := hρ.reciprocal_diverges 1 zero_lt_one (1 / ε)
  have hle := intervalIntegral.integral_mono_on (μ := volume) ha1.le
    (hρ.reciprocal_intervalIntegrable ha zero_lt_one)
    (continuous_const.intervalIntegrable a 1)
    (fun u (hu : u ∈ Icc a 1) =>
      one_div_le_one_div_of_le hε (h u (ha.trans_le hu.1)))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hprod := mul_pos ha (one_div_pos.mpr hε)
  nlinarith

/-- The positive one-sided limit is zero even when the modulus has jumps.
This is the precise content of the source's observation about ρ at0. -/
lemma tendsto_zero : Tendsto ρ (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with x hx
    exact ha.trans (hρ.positive x hx)
  · intro a ha
    obtain ⟨δ, hδ, hval⟩ := hρ.exists_small_value ha
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with x hx hxδ
    exact (hρ.monotone hx hδ hxδ.le).trans_lt hval

/-- A uniform squared modulus gives uniform continuity on the actual state
domain, with no assumption at all on σ outside that domain. -/
lemma uniformContinuousOn_noise (σ : ℝ → ℝ) (D : Set ℝ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y) ^ 2 ≤ (c : ℝ) * ρ |x - y|) :
    UniformContinuousOn σ D := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hc : 0 ≤ (c : ℝ) := c.coe_nonneg
  have heps : 0 < ε ^ 2 / ((c : ℝ) + 1) := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨δ, hδ, hval⟩ := hρ.exists_small_value heps
  refine ⟨δ, hδ, fun x hx y hy hdist => ?_⟩
  by_cases hxy : x = y
  · subst y
    simpa only [dist_self] using hε
  · have hxy0 : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hlt : |x - y| < δ := by simpa only [Real.dist_eq] using hdist
    have hρle := hρ.monotone hxy0 hδ hlt.le
    have hno := hnoise x hx y hy hxy
    have hbound := mul_le_mul_of_nonneg_left hρle hc
    have hval' := (lt_div_iff₀ (show 0 < (c : ℝ) + 1 by positivity)).mp hval
    have hρδ := hρ.positive δ hδ
    have hsq : (σ x - σ y) ^ 2 < ε ^ 2 := by nlinarith
    simpa only [Real.dist_eq] using abs_lt_of_sq_lt_sq hsq hε.le

/-- (YW) implies continuity of the actual noise coefficient on its domain. -/
lemma continuousOn_noise (σ : ℝ → ℝ) (D : Set ℝ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y) ^ 2 ≤ (c : ℝ) * ρ |x - y|) :
    ContinuousOn σ D :=
  (hρ.uniformContinuousOn_noise σ D c hnoise).continuousOn

end YWModulusData
end InterlacingDiffusions.Analysis
