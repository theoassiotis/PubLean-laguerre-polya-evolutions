module

public import InverseWishart.FiniteKernelDraft

/-! The exact inversion and scale conversion in Proposition 4.2. -/

@[expose] public section

open Filter Set

namespace InverseWishart

open Draft

theorem continuous_reciprocalEight : Continuous reciprocalEight := by
  apply Continuous.subtype_mk
  exact continuous_const.div continuous_subtype_val fun x => x.property.ne'

/-- The finite kernel at inverse-Wishart scale is the hard-edge kernel pulled back by (8/x). -/
theorem scaledInverseLaguerreKernel_eq_hardEdge (ν : ℝ) {N : ℕ} (hN : 0 < N)
    (x y : Positive) :
    scaledInverseLaguerreKernel ν N x y =
      (8 / (x.val * y.val)) *
        hardEdgeLaguerreKernel ν N (reciprocalEight x) (reciprocalEight y) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hscale (z : Positive) :
      2 / ((N : ℝ) * z.val) = (reciprocalEight z).val / (4 * (N : ℝ)) := by
    change 2 / ((N : ℝ) * z.val) = (8 / z.val) / (4 * (N : ℝ))
    field_simp [hn.ne', z.property.ne']
    norm_num
  simp only [scaledInverseLaguerreKernel, hardEdgeLaguerreKernel, dite_eq_left hN, ← mul_assoc]
  congr 1
  · field_simp [hn.ne', x.property.ne', y.property.ne']
    norm_num
  · congr 1 <;> exact Subtype.ext (hscale _)

/-- The implication from the ordinary Laguerre hard edge to Proposition 4.2's kernel limit. -/
theorem inverseLaguerreKernelLimit_of_hardEdge (hh : LaguerreHardEdgeLimit) :
    InverseLaguerreKernelLimit := by
  intro ν hν C hC
  let T : Positive × Positive → Positive × Positive :=
    fun p => (reciprocalEight p.1, reciprocalEight p.2)
  let j : Positive × Positive → ℝ := fun p => 8 / (p.1.val * p.2.val)
  have hT : Continuous T :=
    (continuous_reciprocalEight.comp continuous_fst).prodMk
      (continuous_reciprocalEight.comp continuous_snd)
  have hj : Continuous j := by
    apply continuous_const.div
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
    exact fun p => mul_ne_zero p.1.property.ne' p.2.property.ne'
  have hjpos (p) : 0 ≤ j p :=
    (div_pos (by norm_num) (mul_pos p.1.property p.2.property)).le
  obtain ⟨B, hB⟩ := hC.bddAbove_image hj.continuousOn
  let M := max 1 B
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hbound (p) (hp : p ∈ C) : |j p| ≤ M := by
    rw [abs_of_nonneg (hjpos p)]
    exact (hB (mem_image_of_mem j hp)).trans (le_max_right ..)
  have h := Metric.tendstoUniformlyOn_iff.mp (hh ν hν (T '' C) (hC.image hT))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h (ε / M) (div_pos hε hM), eventually_gt_atTop (0 : ℕ)] with N hN hNpos p hp
  have he := hN (T p) (mem_image_of_mem T hp)
  change dist (j p * besselKernel ν (T p).1 (T p).2)
    (scaledInverseLaguerreKernel ν N p.1 p.2) < ε
  rw [scaledInverseLaguerreKernel_eq_hardEdge ν hNpos, Real.dist_eq, ← mul_sub, abs_mul]
  change |j p| * |besselKernel ν (T p).1 (T p).2 -
    hardEdgeLaguerreKernel ν N (T p).1 (T p).2| < ε
  rw [← Real.dist_eq]
  calc
    _ ≤ M * dist (besselKernel ν (T p).1 (T p).2)
      (hardEdgeLaguerreKernel ν N (T p).1 (T p).2) :=
        mul_le_mul_of_nonneg_right (hbound p hp) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left he hM
    _ = ε := by field_simp [hM.ne']

end InverseWishart
