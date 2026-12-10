module

public import OrbitalBeta.Foundations.DunklTaylorGlobalEigenfunction

/-! Actual complex linearity of the global integral Dunkl operator on C1
functions, and its action on arbitrary finite spectral kernel combinations.
Every additive integral step has actual interval-integrability hypotheses. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Actual derivative continuity supplies integrability along every swap segment. -/
theorem intervalIntegrable_swapDerivative (i j : σ) (f : (σ → ℂ) → ℂ)
    (hdf : Continuous (fun w => fderiv ℂ f w)) (z : σ → ℂ) :
    IntervalIntegrable (fun t : ℝ =>
      fderiv ℂ f (swapSegment i j z t) (Pi.single i 1-Pi.single j 1)) volume 0 1 :=
  ((hdf.comp ((continuous_swapSegment i j).comp
    (continuous_const.prodMk continuous_id))).clm_apply continuous_const).intervalIntegrable 0 1

omit [Fintype σ] in
@[simp] theorem analyticSwapDividedDifference_zero (i j : σ) (z : σ → ℂ) :
    analyticSwapDividedDifference i j (fun _ => 0) z = 0 := by
  simp [analyticSwapDividedDifference]

theorem analyticSwapDividedDifference_add (i j : σ) (f g : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hdf : Continuous (fun w => fderiv ℂ f w))
    (hdg : Continuous (fun w => fderiv ℂ g w)) (z : σ → ℂ) :
    analyticSwapDividedDifference i j (fun w => f w+g w) z =
      analyticSwapDividedDifference i j f z+analyticSwapDividedDifference i j g z := by
  unfold analyticSwapDividedDifference
  simp_rw [fderiv_fun_add (hf _) (hg _), add_apply]
  exact intervalIntegral.integral_add
    (intervalIntegrable_swapDerivative i j f hdf z)
    (intervalIntegrable_swapDerivative i j g hdg z)

/-- Constant complex scalar multiplication commutes with the actual integral
operator. The scalar integral identity is valid without extra integrability. -/
theorem analyticSwapDividedDifference_const_mul (i j : σ) (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (c : ℂ) (z : σ → ℂ) :
    analyticSwapDividedDifference i j (fun w => c*f w) z =
      c*analyticSwapDividedDifference i j f z := by
  unfold analyticSwapDividedDifference
  simp_rw [fderiv_const_mul (hf _) c, smul_apply, smul_eq_mul]
  exact intervalIntegral.integral_const_mul c _

theorem analyticSwapDividedDifference_finsetSum {ι : Type*} (s : Finset ι)
    (F : ι → (σ → ℂ) → ℂ) (hF : ∀ r ∈ s, Differentiable ℂ (F r))
    (hdF : ∀ r ∈ s, Continuous (fun w => fderiv ℂ (F r) w))
    (i j : σ) (z : σ → ℂ) :
    analyticSwapDividedDifference i j (fun w => ∑ r ∈ s, F r w) z =
      ∑ r ∈ s, analyticSwapDividedDifference i j (F r) z := by
  have hderiv (w : σ → ℂ) :
      fderiv ℂ (fun v => ∑ r ∈ s, F r v) w = ∑ r ∈ s, fderiv ℂ (F r) w :=
    fderiv_fun_sum (fun r hr => hF r hr w)
  unfold analyticSwapDividedDifference
  simp_rw [hderiv, sum_apply]
  exact intervalIntegral.integral_finsetSum (fun r hr =>
    intervalIntegrable_swapDerivative i j (F r) (hdF r hr) z)

@[simp] theorem dunklAnalytic_zero (κ : ℝ) (i : σ) (z : σ → ℂ) :
    dunklAnalytic κ i (fun _ => 0) z = 0 := by
  simp [dunklAnalytic]

theorem dunklAnalytic_add (κ : ℝ) (i : σ) (f g : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hdf : Continuous (fun w => fderiv ℂ f w))
    (hdg : Continuous (fun w => fderiv ℂ g w)) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w => f w+g w) z =
      dunklAnalytic κ i f z+dunklAnalytic κ i g z := by
  unfold dunklAnalytic
  simp_rw [fderiv_fun_add (hf _) (hg _), add_apply,
    analyticSwapDividedDifference_add i _ f g hf hg hdf hdg,
    Finset.sum_add_distrib, mul_add]
  ring

theorem dunklAnalytic_const_mul (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (c : ℂ) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w => c*f w) z = c*dunklAnalytic κ i f z := by
  unfold dunklAnalytic
  simp_rw [fderiv_const_mul (hf _) c, smul_apply, smul_eq_mul,
    analyticSwapDividedDifference_const_mul i _ f hf c]
  rw [← Finset.mul_sum]
  ring

theorem dunklAnalytic_finsetSum {ι : Type*} (κ : ℝ) (i : σ) (s : Finset ι)
    (F : ι → (σ → ℂ) → ℂ) (hF : ∀ r ∈ s, Differentiable ℂ (F r))
    (hdF : ∀ r ∈ s, Continuous (fun w => fderiv ℂ (F r) w)) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w => ∑ r ∈ s, F r w) z =
      ∑ r ∈ s, dunklAnalytic κ i (F r) z := by
  have hderiv : fderiv ℂ (fun w => ∑ r ∈ s, F r w) z =
      ∑ r ∈ s, fderiv ℂ (F r) z := fderiv_fun_sum (fun r hr => hF r hr z)
  unfold dunklAnalytic
  rw [hderiv, sum_apply]
  simp_rw [analyticSwapDividedDifference_finsetSum s F hF hdF]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

omit [DecidableEq σ] in
theorem continuous_fderiv_add (f g : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hdf : Continuous (fun w => fderiv ℂ f w))
    (hdg : Continuous (fun w => fderiv ℂ g w)) :
    Continuous (fun w => fderiv ℂ (fun v => f v+g v) w) := by
  have heq : (fun w => fderiv ℂ (fun v => f v+g v) w) =
      fun w => fderiv ℂ f w+fderiv ℂ g w :=
    funext fun w => fderiv_fun_add (hf w) (hg w)
  rw [heq]
  exact hdf.add hdg

omit [DecidableEq σ] in
theorem continuous_fderiv_const_mul (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hdf : Continuous (fun w => fderiv ℂ f w)) (c : ℂ) :
    Continuous (fun w => fderiv ℂ (fun v => c*f v) w) := by
  have heq : (fun w => fderiv ℂ (fun v => c*f v) w) =
      fun w => c • fderiv ℂ f w := funext fun w => fderiv_const_mul (hf w) c
  rw [heq]
  exact (continuous_const : Continuous (fun _ : (σ → ℂ) => c)).smul hdf

omit [DecidableEq σ] in
theorem continuous_fderiv_finsetSum {ι : Type*} (s : Finset ι)
    (F : ι → (σ → ℂ) → ℂ) (hF : ∀ r ∈ s, Differentiable ℂ (F r))
    (hdF : ∀ r ∈ s, Continuous (fun w => fderiv ℂ (F r) w)) :
    Continuous (fun w => fderiv ℂ (fun v => ∑ r ∈ s, F r v) w) := by
  have heq : (fun w => fderiv ℂ (fun v => ∑ r ∈ s, F r v) w) =
      fun w => ∑ r ∈ s, fderiv ℂ (F r) w :=
    funext fun w => fderiv_fun_sum (fun r hr => hF r hr w)
  rw [heq]
  exact continuous_finsetSum _ hdF

/-- Every finite spectral kernel combination is actually complex differentiable. -/
theorem differentiable_dunklTaylorSum_finsetCombination {ι : Type*}
    (κ : ℝ) (hκ : 0 ≤ κ) (s : Finset ι) (a : ι → σ → ℝ) (c : ι → ℂ) :
    Differentiable ℂ (fun z => ∑ r ∈ s, c r*dunklTaylorSum κ hκ (a r) z) := by
  intro z
  exact (HasFDerivAt.fun_sum (fun r _ =>
    ((differentiable_dunklTaylorSum κ hκ (a r) z).hasFDerivAt.const_mul (c r)))).differentiableAt

/-- Its actual ordinary derivative is continuous on the whole complex space. -/
theorem continuous_fderiv_dunklTaylorSum_finsetCombination {ι : Type*}
    (κ : ℝ) (hκ : 0 ≤ κ) (s : Finset ι) (a : ι → σ → ℝ) (c : ι → ℂ) :
    Continuous (fun z => fderiv ℂ
      (fun w => ∑ r ∈ s, c r*dunklTaylorSum κ hκ (a r) w) z) := by
  apply continuous_fderiv_finsetSum
  · intro r _
    exact (differentiable_dunklTaylorSum κ hκ (a r)).const_mul (c r)
  · intro r _
    exact continuous_fderiv_const_mul _ (differentiable_dunklTaylorSum κ hκ (a r))
      (continuous_fderiv_dunklTaylorSum κ hκ (a r)) (c r)

/-- The actual global operator acts spectrally on every finite combination,
including at collisions and for arbitrary real spectra. -/
theorem dunklAnalytic_dunklTaylorSum_finsetCombination {ι : Type*}
    (κ : ℝ) (hκ : 0 ≤ κ) (s : Finset ι) (a : ι → σ → ℝ) (c : ι → ℂ)
    (i : σ) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w => ∑ r ∈ s, c r*dunklTaylorSum κ hκ (a r) w) z =
      ∑ r ∈ s, c r*(a r i : ℂ)*dunklTaylorSum κ hκ (a r) z := by
  rw [dunklAnalytic_finsetSum κ i s
    (fun r w => c r*dunklTaylorSum κ hκ (a r) w)
    (fun r _ => (differentiable_dunklTaylorSum κ hκ (a r)).const_mul (c r))
    (fun r _ => continuous_fderiv_const_mul _ (differentiable_dunklTaylorSum κ hκ (a r))
      (continuous_fderiv_dunklTaylorSum κ hκ (a r)) (c r))]
  apply Finset.sum_congr rfl
  intro r _
  rw [dunklAnalytic_const_mul κ i _ (differentiable_dunklTaylorSum κ hκ (a r)),
    dunklAnalytic_dunklTaylorSum]
  ring

end OrbitalBeta.Foundations
