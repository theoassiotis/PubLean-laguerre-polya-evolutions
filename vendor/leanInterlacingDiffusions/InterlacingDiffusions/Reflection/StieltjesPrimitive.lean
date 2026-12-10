module

public import InterlacingDiffusions.Reflection.StieltjesMesh

/-! Continuity and increments of the actual Stieltjes primitive. These are
pathwise statements about the original regulator measure, with no stochastic
measurability or martingale assertion.
Reuse: Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Reflection

/-- The actual Stieltjes integral on the compact time prefix. -/
def stieltjesPrimitive (k : StieltjesFunction ℝ≥0) (L : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  ∫ t in Icc 0 T, L t ∂k.measure

@[simp] theorem stieltjesPrimitive_zero (k : StieltjesFunction ℝ≥0) (L : ℝ≥0 → ℝ) :
    stieltjesPrimitive k L 0 = 0 := by
  rw [stieltjesPrimitive, integral_Icc_eq_integral_Ioc' (stieltjes_measure_singleton_zero k)]
  simp

/-- Every continuous prefix weight is integrable for the actual regulator measure. -/
theorem integrableOn_stieltjesPrefix (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {U : ℝ≥0} (hL : ContinuousOn L (Icc 0 U)) :
    IntegrableOn L (Icc 0 U) k.measure := hL.integrableOn_Icc

/-- The primitive increment is the actual integral over the intervening half-open interval. -/
theorem stieltjesPrimitive_increment (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {U S T : ℝ≥0} (hL : ContinuousOn L (Icc 0 U))
    (hST : S ≤ T) (hTU : T ≤ U) :
    stieltjesPrimitive k L T - stieltjesPrimitive k L S =
      ∫ t in Ioc S T, L t ∂k.measure := by
  have hi := integrableOn_stieltjesPrefix k hL
  have h₁ : IntegrableOn L (Ioc 0 S) k.measure := hi.mono_set (by
    intro t ht; exact ⟨zero_le, ht.2.trans (hST.trans hTU)⟩)
  have h₂ : IntegrableOn L (Ioc S T) k.measure := hi.mono_set (by
    intro t ht; exact ⟨zero_le, ht.2.trans hTU⟩)
  have h := setIntegral_union (μ := k.measure) (f := L)
    (Ioc_disjoint_Ioc_of_le (show S ≤ S from le_rfl)) measurableSet_Ioc h₁ h₂
  rw [Ioc_union_Ioc_eq_Ioc (show 0 ≤ S from zero_le) hST] at h
  simp only [stieltjesPrimitive,
    integral_Icc_eq_integral_Ioc' (stieltjes_measure_singleton_zero k)]
  linarith

/-- A bound on the actual continuous weight bounds primitive increments by the
actual Stieltjes mass, which is `k T - k S` on an ordered interval. -/
theorem norm_stieltjesPrimitive_increment_le (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {U S T : ℝ≥0} (hL : ContinuousOn L (Icc 0 U))
    (hST : S ≤ T) (hTU : T ≤ U) {C : ℝ}
    (hbound : ∀ t ∈ Icc 0 U, ‖L t‖ ≤ C) :
    ‖stieltjesPrimitive k L T - stieltjesPrimitive k L S‖ ≤ C * (k T - k S) := by
  rw [stieltjesPrimitive_increment k hL hST hTU]
  have hfinite : k.measure (Ioc S T) < ∞ := by
    rw [k.measure_Ioc]; exact ENNReal.ofReal_lt_top
  have hreal : k.measure.real (Ioc S T) = k T - k S := by
    rw [Measure.real, k.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (k.mono hST))]
  rw [← hreal]
  exact norm_setIntegral_le_of_norm_le_const hfinite
    (fun t ht => hbound t ⟨zero_le, ht.2.trans hTU⟩)

private theorem norm_stieltjesPrimitive_sub_le (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {U S T : ℝ≥0} (hL : ContinuousOn L (Icc 0 U))
    (hSU : S ≤ U) (hTU : T ≤ U) {C : ℝ}
    (hbound : ∀ t ∈ Icc 0 U, ‖L t‖ ≤ C) :
    ‖stieltjesPrimitive k L S - stieltjesPrimitive k L T‖ ≤ C * |k S - k T| := by
  rcases le_total S T with hST | hTS
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (k.mono hST)), neg_sub]
    exact norm_stieltjesPrimitive_increment_le k hL hST hTU hbound
  · rw [abs_of_nonneg (sub_nonneg.mpr (k.mono hTS))]
    exact norm_stieltjesPrimitive_increment_le k hL hTS hSU hbound

/-- Prefix continuity of the regulator and the weight gives uniform continuity
of the actual primitive on the same compact prefix. -/
theorem uniformContinuousOn_stieltjesPrimitive (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {U : ℝ≥0} (hk : ContinuousOn k (Icc 0 U))
    (hL : ContinuousOn L (Icc 0 U)) :
    UniformContinuousOn (stieltjesPrimitive k L) (Icc 0 U) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hC0 : 0 ≤ C := (norm_nonneg (L 0)).trans (hC 0 ⟨le_rfl, zero_le⟩)
  have hkuc := isCompact_Icc.uniformContinuousOn_of_continuous hk
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hkuc η hη
  refine ⟨δ, hδ, ?_⟩
  intro S hS T hT hST
  have hsmall : |k S - k T| < η := by
    simpa only [Real.dist_eq] using hcontrol S hS T hT hST
  rw [dist_eq_norm]
  calc
    _ ≤ C * |k S - k T| := norm_stieltjesPrimitive_sub_le k hL hS.2 hT.2 hC
    _ ≤ C * η := mul_le_mul_of_nonneg_left hsmall.le hC0
    _ < ε := by
      have hid : η * (C + 1) = ε := by
        dsimp [η]; exact div_mul_cancel₀ _ (by linarith)
      nlinarith

/-- A continuous regulator and continuous weight have a continuous actual
Stieltjes primitive, including at the initial time. -/
theorem continuous_stieltjesPrimitive (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    {L : ℝ≥0 → ℝ} (hL : Continuous L) : Continuous (stieltjesPrimitive k L) := by
  apply continuous_iff_continuousAt.mpr
  intro T
  have hprefix := (uniformContinuousOn_stieltjesPrimitive k
    (U := T + 1) hk.continuousOn hL.continuousOn).continuousOn
  apply hprefix.continuousAt
  have hset : Icc (0 : ℝ≥0) (T + 1) = Iic (T + 1) := by ext t; simp
  rw [hset]
  exact Iic_mem_nhds (by simp)

/-- The actual signed regulator primitive is the lower integral minus the upper integral. -/
def stieltjesNetPrimitive (kL kU : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  stieltjesPrimitive kL L T - stieltjesPrimitive kU L T

@[simp] theorem stieltjesNetPrimitive_zero (kL kU : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) : stieltjesNetPrimitive kL kU L 0 = 0 := by
  simp [stieltjesNetPrimitive]

/-- Continuity of the signed primitive uses the two actual Stieltjes primitives. -/
theorem continuous_stieltjesNetPrimitive (kL kU : StieltjesFunction ℝ≥0)
    (hkL : Continuous kL) (hkU : Continuous kU)
    {L : ℝ≥0 → ℝ} (hL : Continuous L) :
    Continuous (stieltjesNetPrimitive kL kU L) :=
  (continuous_stieltjesPrimitive kL hkL hL).sub (continuous_stieltjesPrimitive kU hkU hL)

end InterlacingDiffusions.Reflection
