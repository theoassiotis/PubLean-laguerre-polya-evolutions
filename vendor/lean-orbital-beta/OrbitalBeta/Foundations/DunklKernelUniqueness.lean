module

public import OrbitalBeta.Foundations.DunklAnalyticEuler
public import OrbitalBeta.Foundations.DunklAnalyticLinearity
public import OrbitalBeta.Foundations.DunklTaylorSumProperties
public import OrbitalBeta.Foundations.RadialPermutationUniqueness

/-! Uniqueness of the normalized joint Dunkl eigenfunction in the explicit
complex C1 class. The radial permutation energy estimate is proved, not an
assumed ODE input. This concerns the NONSYMMETRIC joint eigenproblem; uniqueness
for the source's symmetric-polynomial Bessel eigenproblem is separate. -/
@[expose] public section
noncomputable section
open MvPolynomial Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem eq_zero_of_dunklAnalytic_jointEigenfunction (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (f : (σ → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z)) (hf0 : f 0 = 0)
    (heigen : ∀ (i : σ) (z : σ → ℂ), dunklAnalytic κ i f z = (a i : ℂ)*f z) :
    f = 0 := by
  funext z
  let Z (e : Equiv.Perm σ) : σ → ℂ := z ∘ e
  let g (e : Equiv.Perm σ) (t : ℝ) := f ((t : ℂ) • Z e)
  let gp (e : Equiv.Perm σ) (t : ℝ) :=
    fderiv ℂ f ((t : ℂ) • Z e) (Z e)
  let c (e : Equiv.Perm σ) : ℂ := ∑ i : σ, (a i : ℂ)*Z e i
  let τ (s : σ × σ) : Equiv.Perm (Equiv.Perm σ) := Equiv.mulRight (Equiv.swap s.1 s.2)
  have hd (e : Equiv.Perm σ) (t : ℝ) (_ht : t ∈ Icc 0 1) :
      HasDerivAt (g e) (gp e t) t := by
    have hline : HasDerivAt (fun r : ℝ => (r : ℂ) • Z e) (Z e) t := by
      have hreal : HasDerivAt (fun r : ℝ => r • Z e) (Z e) t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (Z e)
      convert hreal using 1
    exact ((hf _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
  have hz (e : Equiv.Perm σ) : g e 0 = 0 := by simp [g, hf0]
  have hEq (e : Equiv.Perm σ) (t : ℝ) (_ht : 0 < t) (_ht1 : t ≤ 1) :
      (t : ℂ)*gp e t = (t : ℂ)*c e*g e t - ((κ/2 : ℝ) : ℂ)*
        ∑ s : σ × σ, (g e t-g (τ s e) t) := by
    let w : σ → ℂ := (t : ℂ) • Z e
    have hE := dunklAnalytic_euler κ f hf hdf w
    have hl : (∑ i : σ, w i*dunklAnalytic κ i f w) = (t : ℂ)*c e*g e t := by
      simp_rw [heigen]
      change (∑ i : σ, ((t : ℂ)*Z e i)*((a i : ℂ)*g e t)) = _
      dsimp only [c]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hr : fderiv ℂ f w w = (t : ℂ)*gp e t := by
      rw [show w = (t : ℂ) • Z e from rfl, map_smul, smul_eq_mul]
    have hs : (∑ i : σ, ∑ j : σ, (f w-f (swapComplexCoordinates i j w))) =
        ∑ s : σ × σ, (g e t-g (τ s e) t) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
    rw [hl, hr, hs] at hE
    push_cast
    linear_combination -(1/2 : ℂ)*hE
  have hzero := radialPermutation_ode_zero τ (κ/2) (by positivity) c g gp hd hz hEq
    (1 : Equiv.Perm σ) 1 (by constructor <;> norm_num)
  simpa only [g, Z, Complex.ofReal_one, one_smul, Equiv.Perm.coe_one,
    Function.comp_id, Pi.zero_apply] using hzero

theorem dunklTaylorSum_unique (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (f : (σ → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z)) (hf0 : f 0 = 1)
    (heigen : ∀ (i : σ) (z : σ → ℂ), dunklAnalytic κ i f z = (a i : ℂ)*f z) :
    f = dunklTaylorSum κ hκ a := by
  let K := dunklTaylorSum κ hκ a
  have hK : Differentiable ℂ K := differentiable_dunklTaylorSum κ hκ a
  have hdK : Continuous (fun z => fderiv ℂ K z) := continuous_fderiv_dunklTaylorSum κ hκ a
  let H : (σ → ℂ) → ℂ := fun z => f z+(-1 : ℂ)*K z
  have hH : Differentiable ℂ H := hf.add (hK.const_mul (-1))
  have hdH : Continuous (fun z => fderiv ℂ H z) :=
    continuous_fderiv_add f (fun z => (-1 : ℂ)*K z) hf (hK.const_mul (-1)) hdf
      (continuous_fderiv_const_mul K hK hdK (-1))
  have hH0 : H 0 = 0 := by simp [H, K, hf0]
  have hHD (i : σ) (z : σ → ℂ) : dunklAnalytic κ i H z = (a i : ℂ)*H z := by
    change dunklAnalytic κ i (fun z => f z+(-1 : ℂ)*K z) z = _
    rw [dunklAnalytic_add κ i f (fun z => (-1 : ℂ)*K z) hf (hK.const_mul (-1))
      hdf (continuous_fderiv_const_mul K hK hdK (-1)),
      dunklAnalytic_const_mul κ i K hK (-1), heigen,
      dunklAnalytic_dunklTaylorSum]
    change (a i : ℂ)*f z+(-1 : ℂ)*((a i : ℂ)*K z) = (a i : ℂ)*(f z+(-1 : ℂ)*K z)
    ring
  have hz := eq_zero_of_dunklAnalytic_jointEigenfunction κ hκ a H hH hdH hH0 hHD
  funext z
  have he := congrFun hz z
  change f z+(-1 : ℂ)*K z = 0 at he
  linear_combination he

/-- The actual joint kernel is adopted only after construction and uniqueness
in the explicitly displayed complex C1 class. This is not the source's
distinct symmetric-polynomial Bessel uniqueness assertion. -/
theorem existsUnique_normalized_dunkl_jointEigenfunction (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) :
    ∃! f : (σ → ℂ) → ℂ, Differentiable ℂ f ∧
      Continuous (fun z => fderiv ℂ f z) ∧ f 0 = 1 ∧
      ∀ (i : σ) (z : σ → ℂ), dunklAnalytic κ i f z = (a i : ℂ)*f z := by
  exact ⟨dunklTaylorSum κ hκ a,
    ⟨differentiable_dunklTaylorSum κ hκ a, continuous_fderiv_dunklTaylorSum κ hκ a,
      dunklTaylorSum_zero_variables κ hκ a, fun i z => dunklAnalytic_dunklTaylorSum κ hκ a i z⟩,
    fun f hf => dunklTaylorSum_unique κ hκ a f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2⟩

end OrbitalBeta.Foundations
