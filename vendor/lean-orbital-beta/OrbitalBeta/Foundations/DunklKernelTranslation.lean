module

public import OrbitalBeta.Foundations.DunklKernelUniqueness
public import OrbitalBeta.Foundations.SymmetricDunklTaylorSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Translation of the actual joint Dunkl kernel and its actual symmetric
permutation average. These concern the constructed functions, with no orbital
or source Bessel identification assumed. -/
@[expose] public section
noncomputable section
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual continuous linear sum of the complex coordinates. -/
def dunklCoordinateSum : (σ → ℂ) →L[ℂ] ℂ :=
  ∑ i : σ, ContinuousLinearMap.proj i

omit [DecidableEq σ] in
@[simp] theorem dunklCoordinateSum_apply (z : σ → ℂ) :
    dunklCoordinateSum z = ∑ i : σ, z i := by
  simp [dunklCoordinateSum]

@[simp] theorem dunklCoordinateSum_single (i : σ) :
    dunklCoordinateSum (Pi.single i 1) = 1 := by
  simp [dunklCoordinateSum_apply, Pi.single_apply]

/-- The entire factor for a real scalar spectral translation. -/
def dunklTranslationFactor (c : ℝ) (z : σ → ℂ) : ℂ :=
  Complex.exp ((c : ℂ) * ∑ i : σ, z i)

omit [DecidableEq σ] in
theorem hasFDerivAt_dunklTranslationFactor (c : ℝ) (z : σ → ℂ) :
    HasFDerivAt (dunklTranslationFactor c)
      (dunklTranslationFactor c z • ((c : ℂ) • dunklCoordinateSum)) z := by
  unfold dunklTranslationFactor
  convert! ((dunklCoordinateSum (σ := σ)).hasFDerivAt.const_mul (c : ℂ)).cexp using 1
  · ext w
    simp
  · simp only [dunklCoordinateSum_apply]

omit [DecidableEq σ] in
theorem differentiable_dunklTranslationFactor (c : ℝ) :
    Differentiable ℂ (dunklTranslationFactor c : (σ → ℂ) → ℂ) :=
  fun z => (hasFDerivAt_dunklTranslationFactor c z).differentiableAt

omit [DecidableEq σ] in
theorem continuous_fderiv_dunklTranslationFactor (c : ℝ) :
    Continuous (fun z : σ → ℂ => fderiv ℂ (dunklTranslationFactor c) z) := by
  simp_rw [(hasFDerivAt_dunklTranslationFactor c _).fderiv]
  exact (differentiable_dunklTranslationFactor c).continuous.smul continuous_const

@[simp] theorem dunklTranslationFactor_swap (c : ℝ) (i j : σ) (z : σ → ℂ) :
    dunklTranslationFactor c (swapComplexCoordinates i j z) = dunklTranslationFactor c z := by
  unfold dunklTranslationFactor swapComplexCoordinates
  rw [Equiv.sum_comp (Equiv.swap i j) z]

omit [DecidableEq σ] in
theorem continuous_fderiv_dunklTranslationFactor_mul (c : ℝ)
    (f : (σ → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z)) :
    Continuous (fun z => fderiv ℂ (fun w => dunklTranslationFactor c w * f w) z) := by
  simp_rw [fderiv_fun_mul (differentiable_dunklTranslationFactor c _) (hf _)]
  exact ((differentiable_dunklTranslationFactor c).continuous.smul hdf).add
    (hf.continuous.smul (continuous_fderiv_dunklTranslationFactor c))

/-- Multiplication by the invariant exponential factor shifts each actual
Dunkl operator by c, including on every collision hyperplane. -/
theorem dunklAnalytic_dunklTranslationFactor_mul (κ c : ℝ) (i : σ)
    (f : (σ → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z)) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w => dunklTranslationFactor c w * f w) z =
      dunklTranslationFactor c z * (dunklAnalytic κ i f z + (c : ℂ) * f z) := by
  have hE := differentiable_dunklTranslationFactor (σ := σ) c
  have hprod : Differentiable ℂ (fun w => dunklTranslationFactor c w * f w) :=
    fun w => (hE w).mul (hf w)
  have hdprod := continuous_fderiv_dunklTranslationFactor_mul c f hf hdf
  have heq : dunklAnalytic κ i (fun w => dunklTranslationFactor c w * f w) =
      fun w => dunklTranslationFactor c w * (dunklAnalytic κ i f w + (c : ℂ) * f w) := by
    apply Continuous.ext_on (dense_dunklRegularFor i)
      (continuous_dunklAnalytic κ i _ hdprod)
      (hE.continuous.mul ((continuous_dunklAnalytic κ i f hdf).add
        (continuous_const.mul hf.continuous)))
    intro w hw
    change dunklAnalytic κ i (fun v => dunklTranslationFactor c v * f v) w =
      dunklTranslationFactor c w * (dunklAnalytic κ i f w + (c : ℂ) * f w)
    rw [dunklAnalytic_eq_offDiagonal κ i (fun v => dunklTranslationFactor c v * f v) hprod hdprod w hw,
      dunklAnalytic_eq_offDiagonal κ i f hf hdf w hw]
    unfold dunklOffDiagonal
    rw [fderiv_fun_mul (hE w) (hf w),
      (hasFDerivAt_dunklTranslationFactor c w).fderiv]
    simp only [add_apply, smul_apply,
      smul_eq_mul, dunklCoordinateSum_single]
    have hsum : (∑ j ∈ Finset.univ.erase i,
        (dunklTranslationFactor c w * f w -
          dunklTranslationFactor c (fun k => w (Equiv.swap i j k)) *
            f (fun k => w (Equiv.swap i j k))) / (w i - w j)) =
        dunklTranslationFactor c w * ∑ j ∈ Finset.univ.erase i,
          (f w - f (fun k => w (Equiv.swap i j k))) / (w i - w j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show dunklTranslationFactor c (fun k => w (Equiv.swap i j k)) =
        dunklTranslationFactor c w from dunklTranslationFactor_swap c i j w]
      ring
    rw [hsum]
    ring
  exact congrFun heq z

/-- A scalar shift of every real spectral coordinate multiplies the actual
joint kernel by the exponential of c times the coordinate sum. -/
theorem dunklTaylorSum_translate_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (c : ℝ) (z : σ → ℂ) :
    dunklTaylorSum κ hκ (fun i => a i + c) z =
      Complex.exp ((c : ℂ) * ∑ i : σ, z i) * dunklTaylorSum κ hκ a z := by
  let H : (σ → ℂ) → ℂ := fun w => dunklTranslationFactor c w * dunklTaylorSum κ hκ a w
  have hK := differentiable_dunklTaylorSum κ hκ a
  have hdK := continuous_fderiv_dunklTaylorSum κ hκ a
  have hH : Differentiable ℂ H := (differentiable_dunklTranslationFactor c).mul hK
  have hdH : Continuous (fun w => fderiv ℂ H w) :=
    continuous_fderiv_dunklTranslationFactor_mul c _ hK hdK
  have hH0 : H 0 = 1 := by simp [H, dunklTranslationFactor]
  have heigen (i : σ) (w : σ → ℂ) :
      dunklAnalytic κ i H w = ((a i + c : ℝ) : ℂ) * H w := by
    rw [show H = (fun v => dunklTranslationFactor c v * dunklTaylorSum κ hκ a v) from rfl,
      dunklAnalytic_dunklTranslationFactor_mul κ c i _ hK hdK,
      dunklAnalytic_dunklTaylorSum]
    push_cast
    ring
  have heq := dunklTaylorSum_unique κ hκ (fun i => a i+c) H hH hdH hH0 heigen
  exact (congrFun heq z).symm

/-- The same translation law holds for the actual symmetric permutation average. -/
theorem symmetricDunklTaylorSum_translate_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (c : ℝ) (z : σ → ℂ) :
    symmetricDunklTaylorSum κ hκ (fun i => a i + c) z =
      Complex.exp ((c : ℂ) * ∑ i : σ, z i) * symmetricDunklTaylorSum κ hκ a z := by
  unfold symmetricDunklTaylorSum
  have he (e : Equiv.Perm σ) : ((fun i => a i+c) ∘ e) = fun i => (a ∘ e) i+c := rfl
  simp_rw [he, dunklTaylorSum_translate_spectrum]
  rw [← Finset.mul_sum]
  ring

@[simp] theorem dunklTaylorSum_constant_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (c : ℝ) (z : σ → ℂ) :
    dunklTaylorSum κ hκ (fun _ : σ => c) z = Complex.exp ((c : ℂ) * ∑ i : σ, z i) := by
  simpa using dunklTaylorSum_translate_spectrum κ hκ (0 : σ → ℝ) c z

@[simp] theorem symmetricDunklTaylorSum_constant_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (c : ℝ) (z : σ → ℂ) :
    symmetricDunklTaylorSum κ hκ (fun _ : σ => c) z =
      Complex.exp ((c : ℂ) * ∑ i : σ, z i) := by
  simpa using symmetricDunklTaylorSum_translate_spectrum κ hκ (0 : σ → ℝ) c z

end OrbitalBeta.Foundations
