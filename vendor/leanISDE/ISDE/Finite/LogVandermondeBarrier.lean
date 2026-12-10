import ISDE.Finite.VandermondeTransform

/-! The deterministic logarithmic Vandermonde barrier for the
unscaled finite-particle diffusion in arXiv:2408.00717v2. -/

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace ISDE.Finite

open ISDE.Approximation

/-- The logarithmic Vandermonde is smooth wherever the Vandermonde is positive. -/
theorem contDiffOn_log_descendingVandermonde (N : ℕ) :
    ContDiffOn ℝ ∞ (Real.log ∘ (descendingVandermonde : (Fin N → ℝ) → ℝ))
      {x | 0 < descendingVandermonde x} :=
  (contDiff_descendingVandermonde.contDiffOn.log fun _ hx => hx.ne')

private theorem contDiff_vandermondeCoordinate {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ ∞ (fun r : ℝ => descendingVandermonde (Function.update x i r)) := by
  apply contDiff_descendingVandermonde.comp
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact contDiff_id
  · simp only [Function.update_of_ne hj]
    exact contDiff_const

private theorem iteratedDeriv_two_log_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x : ℝ} (hx : f x ≠ 0) :
    iteratedDeriv 2 (Real.log ∘ f) x = iteratedDeriv 2 f x / f x - (deriv f x / f x) ^ 2 := by
  have hNear : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
    hf.continuous.continuousAt (isOpen_ne.mem_nhds hx)
  have h1 : deriv (Real.log ∘ f) =ᶠ[𝓝 x] (fun y => deriv f y / f y) := by
    filter_upwards [hNear] with y hy
    exact (((hf.differentiable (by norm_num)).differentiableAt : DifferentiableAt ℝ f y).hasDerivAt.log hy).deriv
  have htwo (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [htwo (Real.log ∘ f), htwo f, h1.deriv_eq]
  have hquot := ((hf.differentiable_deriv_two.differentiableAt :
    DifferentiableAt ℝ (deriv f) x).hasDerivAt.div
    ((hf.differentiable (by norm_num)).differentiableAt : DifferentiableAt ℝ f x).hasDerivAt hx).deriv
  change deriv (deriv f / f) x = _
  rw [hquot]
  field_simp [hx]

/-- The coordinate derivative of the logarithmic Vandermonde at a strictly
decreasing row, with the literal sum over the other coordinates. -/
theorem deriv_log_descendingVandermonde_coordinate {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (i : Fin N) :
    deriv (fun r => Real.log (descendingVandermonde (Function.update x i r))) (x i) =
      ∑ j ∈ univ.erase i, (x i - x j)⁻¹ := by
  let f (r : ℝ) := descendingVandermonde (Function.update x i r)
  have hf : ContDiff ℝ ∞ f := contDiff_vandermondeCoordinate x i
  have hfx : f (x i) = descendingVandermonde x := by simp [f]
  have hnonzero : f (x i) ≠ 0 := hfx ▸ (descendingVandermonde_pos hx).ne'
  have hlog : deriv (Real.log ∘ f) (x i) = deriv f (x i) / f (x i) :=
    ((hf.differentiable (by simp)).differentiableAt.hasDerivAt.log hnonzero).deriv
  change deriv (Real.log ∘ f) (x i) = _
  rw [hlog, hfx]
  change deriv (fun r => descendingVandermonde (Function.update x i r)) (x i) / descendingVandermonde x = _
  rw [deriv_descendingVandermonde_coordinate x hx.injective, mul_div_cancel_left₀ _ (descendingVandermonde_pos hx).ne']

/-- The second logarithmic coordinate derivative expressed through the
second derivative of the Vandermonde itself. -/
theorem iteratedDeriv_two_log_descendingVandermonde_coordinate {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (i : Fin N) :
    iteratedDeriv 2 (fun r => Real.log (descendingVandermonde (Function.update x i r))) (x i) =
      iteratedDeriv 2 (fun r => descendingVandermonde (Function.update x i r)) (x i) /
        descendingVandermonde x - (∑ j ∈ univ.erase i, (x i - x j)⁻¹) ^ 2 := by
  let f (r : ℝ) := descendingVandermonde (Function.update x i r)
  have hf : ContDiff ℝ 2 f := (contDiff_vandermondeCoordinate x i).of_le (by simp)
  have hfx : f (x i) = descendingVandermonde x := by simp [f]
  have hnonzero : f (x i) ≠ 0 := hfx ▸ (descendingVandermonde_pos hx).ne'
  change iteratedDeriv 2 (Real.log ∘ f) (x i) = iteratedDeriv 2 f (x i) / descendingVandermonde x - _
  rw [iteratedDeriv_two_log_comp hf hnonzero, hfx]
  change _ / _ - (deriv (fun r => descendingVandermonde (Function.update x i r)) (x i) /
    descendingVandermonde x) ^ 2 = _
  rw [deriv_descendingVandermonde_coordinate x hx.injective, mul_div_cancel_left₀ _ (descendingVandermonde_pos hx).ne']

/-- On every strictly decreasing real row, the unscaled generator of the
logarithmic Vandermonde is the Doob eigenvalue plus a nonnegative square sum. -/
theorem unscaledInteractingGenerator_log_descendingVandermonde (η : ℝ) {N : ℕ}
    (x : Fin N → ℝ) (hx : StrictAnti x) :
    unscaledInteractingGenerator η (Real.log ∘ descendingVandermonde) x =
      vandermondeEigenvalue η N +
        (1 / 2) * ∑ i : Fin N, (x i) ^ 2 * (∑ j ∈ univ.erase i, (x i - x j)⁻¹) ^ 2 := by
  let S (i : Fin N) := ∑ j ∈ univ.erase i, (x i - x j)⁻¹
  have hΔ := (descendingVandermonde_pos hx).ne'
  calc
    _ = ∑ i, (scalarGenerator η N (fun r => descendingVandermonde (Function.update x i r)) (x i) /
        descendingVandermonde x + (1 / 2) * ((x i) ^ 2 * (S i) ^ 2)) := by
      unfold unscaledInteractingGenerator
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply]
      rw [deriv_log_descendingVandermonde_coordinate x hx i,
        iteratedDeriv_two_log_descendingVandermonde_coordinate x hx i,
        ← add_logVandermonde_eq_unscaledInteractingDrift η x hx.injective i,
        scalarGenerator, iteratedDeriv_one, deriv_descendingVandermonde_coordinate x hx.injective i]
      dsimp only [S]
      field_simp [hΔ]
      ring
    _ = independentGenerator η descendingVandermonde x / descendingVandermonde x +
        (1 / 2) * ∑ i, (x i) ^ 2 * (S i) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.mul_sum, independentGenerator]
    _ = _ := by
      rw [independentGenerator_descendingVandermonde, mul_div_cancel_right₀ _ hΔ]

/-- The finite logarithmic barrier has drift bounded below by the Doob eigenvalue. -/
theorem vandermondeEigenvalue_le_unscaledInteractingGenerator_log (η : ℝ) {N : ℕ}
    (x : Fin N → ℝ) (hx : StrictAnti x) :
    vandermondeEigenvalue η N ≤ unscaledInteractingGenerator η (Real.log ∘ descendingVandermonde) x := by
  rw [unscaledInteractingGenerator_log_descendingVandermonde η x hx]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- On any compact coordinate set the logarithmic Vandermonde is
bounded above along the strictly decreasing rows in that set. -/
theorem exists_upperBound_log_descendingVandermonde_of_isCompact {N : ℕ} {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) : ∃ C : ℝ, ∀ x ∈ K, StrictAnti x → Real.log (descendingVandermonde x) ≤ C := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn contDiff_descendingVandermonde.continuous.continuousOn
  refine ⟨Real.log (max R 1), fun x hx hs => Real.log_le_log (descendingVandermonde_pos hs) ?_⟩
  exact (Real.le_norm_self _).trans ((hR x hx).trans (le_max_left _ _))

/-- A repeated coordinate makes the descending Vandermonde vanish. -/
theorem descendingVandermonde_eq_zero_of_not_injective {N : ℕ} (x : Fin N → ℝ)
    (hx : ¬Function.Injective x) : descendingVandermonde x = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hx
  rw [descendingVandermonde_eq_product]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Finset.prod_eq_zero (mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (sub_eq_zero.mpr hij))
  · exact Finset.prod_eq_zero (mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (sub_eq_zero.mpr hij.symm))

/-- Approaching any collision configuration through strictly decreasing
rows drives the logarithmic Vandermonde to minus infinity. -/
theorem tendsto_log_descendingVandermonde_at_collision {N : ℕ} (x : Fin N → ℝ)
    (hx : ¬Function.Injective x) :
    Tendsto (Real.log ∘ descendingVandermonde) (𝓝[{y | StrictAnti y}] x) atBot := by
  apply Real.tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => descendingVandermonde_pos hy⟩
  have hd : Tendsto descendingVandermonde (𝓝[{y | StrictAnti y}] x) (𝓝 (descendingVandermonde x)) :=
    contDiff_descendingVandermonde.continuous.continuousAt.continuousWithinAt
  rw [descendingVandermonde_eq_zero_of_not_injective x hx] at hd
  exact hd

end ISDE.Finite
