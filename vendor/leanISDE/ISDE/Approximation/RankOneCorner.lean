import ISDE.Approximation.OrbitalUniformApprox

/-! The rank-one case of the uniform ordered corner approximation.
The derivative determinant reduces to the actual scalar spline law. -/

open Filter MeasureTheory
open scoped ContDiff Topology ZeroAtInfty

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

private theorem symmetrizeRowMeasure_rankOne (μ : Measure (Row 1)) :
    symmetrizeRowMeasure μ = μ.map (fun b : Row 1 => b.val) := by
  unfold symmetrizeRowMeasure
  simp [rowPermutationSum]

private theorem weakSplineDeterminant_rankOne (μ : Measure ℝ)
    {g : (Fin 1 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    weakSplineDeterminant (fun _ => μ) (vandermondeTest hg hs) =
      ∫ z, g (fun _ => z) ∂μ := by
  have hΔ (x : Fin 1 → ℝ) : descendingVandermonde x = 1 := by
    simp [descendingVandermonde_eq_product]
  have hd : ∀ σ : Equiv.Perm (Fin 1), determinantDirections σ = [] := by
    intro σ
    simp [determinantDirections, List.ofFn_succ]
  have hdefault : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  simp only [weakSplineDeterminant, fullDeterminantPrefactor, hd, List.reverse_nil,
    applyDirections_nil, Function.comp_def, Fin.prod_univ_one, Fin.val_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, mul_one,
    Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_mul,
    Fintype.sum_unique, hdefault, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, vandermondeTest_apply, hΔ, one_mul]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ∀ x : Fin 1 → ℝ, (fun _ : Fin 1 => e x) = x := by
    intro x
    funext i
    fin_cases i
    rfl
  have h := ((measurePreserving_funUnique μ (Fin 1)).integral_comp e.measurableEmbedding
    (fun z => g (fun _ => z)))
  change (∫ x, g (fun _ => e x) ∂Measure.pi (fun _ => μ)) = _ at h
  simpa only [he] using h

private theorem integral_symmetrizeRankOne_as_scalar (μ : Measure (Row 1)) (g : (Fin 1 → ℝ) → ℝ)
    (hg : Continuous g) :
    (∫ y, g y ∂symmetrizeRowMeasure μ) =
      ∫ z, g (fun _ => z) ∂μ.map (fun a : Row 1 => a.val 0) := by
  have h₀ : Measurable (fun a : Row 1 => a.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hv : Measurable (fun a : Row 1 => a.val) := measurable_subtype_coe
  have hc : Continuous (fun z : ℝ => g (fun _ : Fin 1 => z)) :=
    hg.comp (continuous_pi fun _ => continuous_id)
  rw [symmetrizeRowMeasure_rankOne,
    integral_map hv.aemeasurable hg.aestronglyMeasurable,
    integral_map h₀.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with a
  congr 1
  funext i
  fin_cases i
  rfl

theorem finiteDACornerSplineIdentityAt_zero : FiniteDACornerSplineIdentityAt 0 := by
  intro n _ b g hg hs
  rw [integral_symmetrizeRankOne_as_scalar _ _ hg.continuous, finiteDACorner_bottom]
  have h : (fun i : Fin 1 => rankOneSpline (splinePrefix (n := n) b.val i)) =
      (fun _ => rankOneSpline b.val) := by
    funext i
    fin_cases i
    rfl
  rw [h, weakSplineDeterminant_rankOne]

theorem boundaryDACornerSplineIdentityAt_zero : BoundaryDACornerSplineIdentityAt 0 := by
  intro w g hg hs
  rw [integral_symmetrizeRankOne_as_scalar _ _ hg.continuous, boundaryDACorner_bottom,
    weakSplineDeterminant_rankOne]

/-- Rank one of Theorem 2.23 for the actual ordered Dixon–Anderson laws. -/
theorem eventually_uniform_DACorner_rankOne
    (f : C₀(Row 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Row (n+1),
      ‖(∫ y, f y ∂boundaryDACorner 0 (embedOrbitalRow n b)) -
        (∫ y, f y ∂finiteDACorner 0 n (Nat.zero_le n) b)‖ < ε :=
  eventually_uniform_DACorner_approximation_at 0 finiteDACornerSplineIdentityAt_zero
    boundaryDACornerSplineIdentityAt_zero f hε

end ISDE.Approximation
