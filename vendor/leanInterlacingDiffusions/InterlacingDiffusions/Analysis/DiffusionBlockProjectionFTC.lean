module

public import InterlacingDiffusions.Analysis.DiffusionBlockProjection

/-! Finite-interval FTC obligations for the initial-Y weighted projection.
All assumptions concern only the actual coordinate intervals. The final
projection is an identity of signed analytic densities, not a stochastic law. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators
namespace InterlacingDiffusions

/-- Explicit local scalar assumptions for integrating the actual weighted
lower block rows. In particular, no determinant integral or coefficient
smoothness is included among these hypotheses. -/
structure DiffusionProjectionLocalData {nx ny : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp a c : Fin ny → ℝ) : Prop where
  ordered : ∀ i, a i ≤ c i
  speed_ne_zero : ∀ i u, u ∈ Icc (a i) (c i) → mhat u ≠ 0
  p_cont : ∀ i k, ContinuousOn (fun u => p u (xp k)) (Icc (a i) (c i))
  p_diff : ∀ i k u, u ∈ Ioo (a i) (c i) → DifferentiableAt ℝ (fun r => p r (xp k)) u
  p_deriv_integrable : ∀ i k, IntegrableOn (deriv (fun r => p r (xp k))) (Icc (a i) (c i)) volume
  F_cont : ∀ i k, ContinuousOn (fun u => F u (yp k)) (Icc (a i) (c i))
  F_deriv : ∀ i k u, u ∈ Ioo (a i) (c i) →
    HasDerivAt (fun r => F r (yp k)) (-phat (yp k) u) u
  reverse_integrable : ∀ i k, IntegrableOn (fun u => phat (yp k) u) (Icc (a i) (c i)) volume
  speed_symm : ∀ i k u, u ∈ Icc (a i) (c i) →
    mhat u * phat u (yp k) = mhat (yp k) * phat (yp k) u

/-- The local scalar assumptions prove integrability of each actual weighted
lower entry; determinant integrability is not an additional assumption. -/
theorem DiffusionProjectionLocalData.integrable_lowerRows {nx ny : ℕ}
    {p F phat : ℝ → ℝ → ℝ} {mhat : ℝ → ℝ}
    {xp : Fin nx → ℝ} {yp a c : Fin ny → ℝ}
    (h : DiffusionProjectionLocalData p F phat mhat xp yp a c)
    (i : Fin ny) (k : Fin nx ⊕ Fin ny) :
    IntegrableOn (diffusionProjectionLowerRows p phat mhat xp yp i k)
      (Icc (a i) (c i)) volume := by
  cases k with
  | inl k =>
    apply (h.p_deriv_integrable i k).neg.congr_fun _ measurableSet_Icc
    intro u hu
    simp [diffusionProjectionLowerRows, h.speed_ne_zero i u hu]
  | inr k =>
    have hi : IntegrableOn (fun u => mhat (yp k) * phat (yp k) u) (Icc (a i) (c i)) volume :=
      (h.reverse_integrable i k).const_mul (mhat (yp k))
    apply hi.congr_fun _ measurableSet_Icc
    intro u hu
    exact (h.speed_symm i k u hu).symm

/-- Finite-interval FTC evaluates each actual weighted lower entry. The only
regularity assumptions are the local scalar fields displayed above. -/
theorem DiffusionProjectionLocalData.integral_lowerRows {nx ny : ℕ}
    {p F phat : ℝ → ℝ → ℝ} {mhat : ℝ → ℝ}
    {xp : Fin nx → ℝ} {yp a c : Fin ny → ℝ}
    (h : DiffusionProjectionLocalData p F phat mhat xp yp a c)
    (i : Fin ny) (k : Fin nx ⊕ Fin ny) :
    (∫ u in Icc (a i) (c i), diffusionProjectionLowerRows p phat mhat xp yp i k u) =
      Sum.elim (fun j => p (a i) (xp j) - p (c i) (xp j))
        (fun j => mhat (yp j) * (F (a i) (yp j) - F (c i) (yp j))) k := by
  cases k with
  | inl k =>
    have he : (∫ u in Icc (a i) (c i), diffusionProjectionLowerRows p phat mhat xp yp i (Sum.inl k) u) =
        ∫ u in Icc (a i) (c i), -deriv (fun r => p r (xp k)) u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simp [diffusionProjectionLowerRows, h.speed_ne_zero i u hu]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (h.ordered i) (h.p_cont i k) (fun u hu => (h.p_diff i k u hu).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (h.ordered i)).mpr
        (h.p_deriv_integrable i k))
    rw [intervalIntegral.integral_of_le (h.ordered i), ← integral_Icc_eq_integral_Ioc] at hFTC
    rw [he, integral_neg, hFTC]
    simp
  | inr k =>
    have he : (∫ u in Icc (a i) (c i), diffusionProjectionLowerRows p phat mhat xp yp i (Sum.inr k) u) =
        mhat (yp k) * ∫ u in Icc (a i) (c i), phat (yp k) u := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact h.speed_symm i k u hu
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (h.ordered i) (h.F_cont i k) (h.F_deriv i k)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (h.ordered i)).mpr
        (h.reverse_integrable i k).neg)
    rw [intervalIntegral.integral_of_le (h.ordered i), ← integral_Icc_eq_integral_Ioc,
      integral_neg] at hFTC
    rw [he]
    change mhat (yp k) * (∫ u in Icc (a i) (c i), phat (yp k) u) =
      mhat (yp k) * (F (a i) (yp k) - F (c i) (yp k))
    congr 1
    linarith

/-- Actual finite-rectangle weighted block projection, with all lower entries
evaluated by local scalar FTC rather than an assumed determinant integral. -/
theorem integral_weighted_diffusionBlockDensity_rectangle_of_local {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (yp a c : Fin ny → ℝ)
    (h : DiffusionProjectionLocalData p F phat mhat xp yp a c) :
    (∫ y : Fin ny → ℝ in Icc a c,
      (∏ i, mhat (y i)) * diffusionBlockDensity b p F phat mhat x xp y yp) =
      (Matrix.fromBlocks (BlockFormula.A p x xp)
        (fun i j => mhat (yp j) * (F (x i) (yp j) - b i j))
        (fun i j => p (a i) (xp j) - p (c i) (xp j))
        (fun i j => mhat (yp j) * (F (a i) (yp j) - F (c i) (yp j)))).det := by
  rw [integral_weighted_diffusionBlockDensity_rectangle b p F phat mhat x xp yp a c
    h.integrable_lowerRows]
  apply congrArg Matrix.det
  ext i k
  cases i with
  | inl i => cases k <;> rfl
  | inr i =>
    change (∫ u in Icc (a i) (c i), diffusionProjectionLowerRows p phat mhat xp yp i k u) = _
    rw [h.integral_lowerRows i k]
    cases k <;> rfl

/-- Initial-Y integration of the literal unequal block formula. The actual
speed weights and source indicator produce exactly the upper determinant,
with the terminal speed product and no factorial. This is the signed analytic
identity underlying Proposition2.16; scalar source assumptions remain explicit. -/
theorem BlockFormula.integral_weighted_unequalDensity {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (h : DiffusionProjectionLocalData p F phat mhat xp yp (lower x) (upper x)) :
    (∫ y : Fin n → ℝ in fibre x,
      (∏ i, mhat (y i)) * BlockFormula.unequalDensity p F phat mhat x xp y yp) =
      (∏ j, mhat (yp j)) * determinantKernel p x xp := by
  rw [fibre]
  simp_rw [BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  erw [integral_weighted_diffusionBlockDensity_rectangle_of_local _ p F phat mhat x xp yp
    (lower x) (upper x) h]
  exact det_diffusionBlock_consecutive_rows (BlockFormula.A p x xp)
    (fun i j => F (x i) (yp j)) (fun j => mhat (yp j))

/-- The actual real normalizing integral of the speed-weighted finite fibre.
Applications must supply integrability and strict positivity separately. -/
def diffusionProjectionNormalizer {n : ℕ} (mhat : ℝ → ℝ)
    (hhat : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∫ y in fibre x, (∏ i, mhat (y i)) * hhat y

/-- Scalar normalized-link intertwining density identity, with the actual
normalizing integrals both integrable and strictly positive. Source-fibre
zeros of hhat are allowed on null sets. This proves integrability of the
composed density as well as its integral; no positive-kernel or law claim is made. -/
theorem BlockFormula.integral_normalized_weighted_unequalDensity {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (hhat : (Fin n → ℝ) → ℝ) (r : ℝ)
    (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (h : DiffusionProjectionLocalData p F phat mhat xp yp (lower x) (upper x))
    (hh : ∀ᵐ y ∂volume.restrict (fibre x), hhat y ≠ 0)
    (hHx : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre x) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat x)
    (hHxp : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre xp) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat xp) :
    IntegrableOn (fun y : Fin n → ℝ =>
      (((∏ i, mhat (y i)) * hhat y) / diffusionProjectionNormalizer mhat hhat x) *
        ((r * hhat yp / hhat y) * BlockFormula.unequalDensity p F phat mhat x xp y yp))
      (fibre x) volume ∧
    (∫ y : Fin n → ℝ in fibre x,
      (((∏ i, mhat (y i)) * hhat y) / diffusionProjectionNormalizer mhat hhat x) *
        ((r * hhat yp / hhat y) * BlockFormula.unequalDensity p F phat mhat x xp y yp)) =
      ((r * diffusionProjectionNormalizer mhat hhat xp / diffusionProjectionNormalizer mhat hhat x) *
        determinantKernel p x xp) *
        (((∏ j, mhat (yp j)) * hhat yp) / diffusionProjectionNormalizer mhat hhat xp) := by
  have hbase : IntegrableOn (fun y : Fin n → ℝ =>
      (∏ i, mhat (y i)) * BlockFormula.unequalDensity p F phat mhat x xp y yp) (fibre x) volume := by
    simpa only [fibre, BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
      integrableOn_weighted_diffusionBlockDensity_rectangle
        (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat x xp yp
        (lower x) (upper x) h.integrable_lowerRows
  have he : (fun y : Fin n → ℝ =>
      (((∏ i, mhat (y i)) * hhat y) / diffusionProjectionNormalizer mhat hhat x) *
        ((r * hhat yp / hhat y) * BlockFormula.unequalDensity p F phat mhat x xp y yp)) =ᵐ[volume.restrict (fibre x)]
      (fun y => (r * hhat yp / diffusionProjectionNormalizer mhat hhat x) *
        ((∏ i, mhat (y i)) * BlockFormula.unequalDensity p F phat mhat x xp y yp)) := by
    filter_upwards [hh] with y hy
    field_simp [hy, hHx.2.ne']
  constructor
  · exact ((hbase.const_mul _).congr he.symm)
  · rw [integral_congr_ae he, integral_const_mul,
      BlockFormula.integral_weighted_unequalDensity p F phat mhat x xp yp h]
    field_simp [hHx.2.ne', hHxp.2.ne']

end InterlacingDiffusions
