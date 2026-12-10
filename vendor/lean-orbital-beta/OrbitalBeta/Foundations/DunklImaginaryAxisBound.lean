module

public import OrbitalBeta.Foundations.DunklKernelUniqueness
public import OrbitalBeta.Foundations.SymmetricDunklTaylorSum
public import OrbitalBeta.Foundations.RadialPermutationEnergyBound
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Imaginary-axis bounds for the actual constructed symmetric Dunkl candidate.
The radial balance uses actual ordinary derivatives and the global integral
Dunkl Euler identity. No orbital representation or source-Bessel identification
is assumed. -/
@[expose] public section
noncomputable section
open Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Actual kernel restricted to a permuted radial line. -/
def dunklOrbitCurve (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ)
    (e : Equiv.Perm σ) (t : ℝ) : ℂ := dunklTaylorSum κ hκ a ((t : ℂ) • (z ∘ e))

/-- Its actual ordinary directional derivative. -/
def dunklOrbitCurveDerivative (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ)
    (e : Equiv.Perm σ) (t : ℝ) : ℂ :=
  fderiv ℂ (dunklTaylorSum κ hκ a) ((t : ℂ) • (z ∘ e)) (z ∘ e)

def dunklOrbitCoefficient (a : σ → ℝ) (z : σ → ℂ) (e : Equiv.Perm σ) : ℂ :=
  ∑ i : σ, (a i : ℂ)*(z ∘ e) i

def dunklOrbitSwapPermutation (s : σ × σ) : Equiv.Perm (Equiv.Perm σ) :=
  Equiv.mulRight (Equiv.swap s.1 s.2)

theorem hasDerivAt_dunklOrbitCurve (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (z : σ → ℂ) (e : Equiv.Perm σ) (t : ℝ) :
    HasDerivAt (dunklOrbitCurve κ hκ a z e) (dunklOrbitCurveDerivative κ hκ a z e t) t := by
  have hline : HasDerivAt (fun r : ℝ => (r : ℂ) • (z ∘ e)) (z ∘ e) t := by
    have hreal : HasDerivAt (fun r : ℝ => r • (z ∘ e)) (z ∘ e) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (z ∘ e)
    convert hreal using 1
  exact (((differentiable_dunklTaylorSum κ hκ a) _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline

/-- Exact actual radial balance, valid also at t=0 and collision points. -/
theorem dunklOrbitCurve_radial_balance (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (z : σ → ℂ) (e : Equiv.Perm σ) (t : ℝ) :
    (t : ℂ)*dunklOrbitCurveDerivative κ hκ a z e t =
      (t : ℂ)*dunklOrbitCoefficient a z e*dunklOrbitCurve κ hκ a z e t-
        ((κ/2 : ℝ) : ℂ)*∑ s : σ × σ,
          (dunklOrbitCurve κ hκ a z e t-
            dunklOrbitCurve κ hκ a z (dunklOrbitSwapPermutation s e) t) := by
  let K := dunklTaylorSum κ hκ a
  let w : σ → ℂ := (t : ℂ) • (z ∘ e)
  have hE := dunklAnalytic_euler κ K (differentiable_dunklTaylorSum κ hκ a)
    (continuous_fderiv_dunklTaylorSum κ hκ a) w
  have hl : (∑ i : σ, w i*dunklAnalytic κ i K w) =
      (t : ℂ)*dunklOrbitCoefficient a z e*dunklOrbitCurve κ hκ a z e t := by
    dsimp only [K]
    simp_rw [dunklAnalytic_dunklTaylorSum]
    change (∑ i : σ, ((t : ℂ)*(z ∘ e) i)*((a i : ℂ)*dunklOrbitCurve κ hκ a z e t)) = _
    dsimp only [dunklOrbitCoefficient]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hr : fderiv ℂ K w w = (t : ℂ)*dunklOrbitCurveDerivative κ hκ a z e t := by
    rw [show w = (t : ℂ) • (z ∘ e) from rfl, map_smul, smul_eq_mul]
    rfl
  have hs : (∑ i : σ, ∑ j : σ, (K w-K (swapComplexCoordinates i j w))) =
      ∑ s : σ × σ, (dunklOrbitCurve κ hκ a z e t-
        dunklOrbitCurve κ hκ a z (dunklOrbitSwapPermutation s e) t) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
  rw [hl, hr, hs] at hE
  push_cast
  linear_combination -(1/2 : ℂ)*hE

/-- Finite Cauchy-Schwarz bounds a normalized complex average by its mean square. -/
theorem norm_average_le_one_of_sum_norm_sq_le_card {I : Type*} [Fintype I] [Nonempty I]
    (v : I → ℂ) (hv : (∑ i : I, ‖v i‖^2) ≤ Fintype.card I) :
    ‖(Fintype.card I : ℂ)⁻¹*(∑ i : I, v i)‖ ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ i : I, ‖v i‖)^2 ≤ (Fintype.card I : ℝ)*(∑ i : I, ‖v i‖^2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (fun i => ‖v i‖)
  have hsn : 0 ≤ ∑ i : I, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hb : (∑ i : I, ‖v i‖) ≤ Fintype.card I := by
    have ht := mul_le_mul_of_nonneg_left hv hN.le
    nlinarith
  calc
    _ = (Fintype.card I : ℝ)⁻¹*‖∑ i : I, v i‖ := by simp only [norm_mul, norm_inv, norm_natCast]
    _ ≤ (Fintype.card I : ℝ)⁻¹*(Fintype.card I : ℝ) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hb) (inv_nonneg.mpr hN.le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN)

omit [DecidableEq σ] in
lemma dunklOrbitCoefficient_imaginary_re_zero (a x : σ → ℝ) (e : Equiv.Perm σ) :
    (dunklOrbitCoefficient a (fun i => Complex.I*(x i : ℂ)) e).re = 0 := by
  simp [dunklOrbitCoefficient, Complex.mul_re, Complex.mul_im]

/-- Actual imaginary orbit energy cannot exceed its initial value, the number of permutations. -/
theorem sum_norm_sq_dunklTaylorSum_imaginary_permutations_le_card
    (κ : ℝ) (hκ : 0 ≤ κ) (a x : σ → ℝ) :
    (∑ e : Equiv.Perm σ, ‖dunklTaylorSum κ hκ a (fun i => Complex.I*(x (e i) : ℂ))‖^2) ≤
      (Fintype.card (Equiv.Perm σ) : ℝ) := by
  let z : σ → ℂ := fun i => Complex.I*(x i : ℂ)
  have hc (e : Equiv.Perm σ) : (dunklOrbitCoefficient a z e).re ≤ 0 := by
    rw [dunklOrbitCoefficient_imaginary_re_zero]
  have he := radialPermutation_energy_one_le_initial
    (dunklOrbitSwapPermutation (σ := σ)) (κ/2) (by positivity)
    (dunklOrbitCoefficient a z) (dunklOrbitCurve κ hκ a z)
    (dunklOrbitCurveDerivative κ hκ a z) hc
    (fun e t _ => hasDerivAt_dunklOrbitCurve κ hκ a z e t)
    (fun e t _ _ => dunklOrbitCurve_radial_balance κ hκ a z e t)
  simpa [radialPermutationEnergy, dunklOrbitCurve, z, Function.comp_def] using he

/-- The actual symmetric Taylor candidate has norm at most one on the imaginary axis.
No orbital representation or source-Bessel identification is an input. -/
theorem norm_symmetricDunklTaylorSum_imaginary_le_one
    (κ : ℝ) (hκ : 0 ≤ κ) (a x : σ → ℝ) :
    ‖symmetricDunklTaylorSum κ hκ a (fun i => Complex.I*(x i : ℂ))‖ ≤ 1 := by
  rw [symmetricDunklTaylorSum_eq_average_variables]
  apply norm_average_le_one_of_sum_norm_sq_le_card
  simpa only [Function.comp_def] using
    sum_norm_sq_dunklTaylorSum_imaginary_permutations_le_card κ hκ a x

end OrbitalBeta.Foundations
