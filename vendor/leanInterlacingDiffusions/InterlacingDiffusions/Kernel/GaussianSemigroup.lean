module

public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.GaussianKM
public import InterlacingDiffusions.Analysis.GaussianConvolution

/-! The actual analytic Gaussian determinant semigroup and its Vandermonde
h-transform. No identification with a killed or reflected stochastic process
is part of these kernel identities. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions

/-- Actual convolution of the nonnegative Gaussian determinant densities on
the strict chamber, in the ENNReal form required for kernel composition. -/
theorem lintegral_gaussianKM_density_comp (n : ℕ) (x z : StrictY n)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫⁻ y : StrictY n,
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a s b) x.val y.val) *
        ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val)
      ∂chamberVolume n) =
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a (s + t) b) x.val z.val) := by
  have hnonneg (y : StrictY n) :
      0 ≤ determinantKernel (fun a b => gaussianPDFReal a s b) x.val y.val :=
    gaussian_determinant_nonneg _ _ s x.property.monotone y.property.monotone
  have hint : Integrable (fun y : StrictY n =>
      determinantKernel (fun a b => gaussianPDFReal a s b) x.val y.val *
        determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val)
      (chamberVolume n) := by
    exact integrable_chamberVolume
      (integrableOn_gaussian_determinant_comp x.val z.val hs ht)
  simp_rw [← ENNReal.ofReal_mul (hnonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_chamberVolume n (fun y =>
      determinantKernel (fun a b => gaussianPDFReal a s b) x.val y *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z.val),
      integral_gaussian_determinant_comp x.val z.val hs ht]
  · exact Filter.Eventually.of_forall (fun y => mul_nonneg (hnonneg y)
      (gaussian_determinant_nonneg _ _ t y.property.monotone z.property.monotone))

/-- Actual positive-time Gaussian determinant kernel composition. -/
theorem gaussianKMPositive_comp (n : ℕ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    gaussianKMPositive n t ∘ₖ gaussianKMPositive n s = gaussianKMPositive n (s + t) := by
  change densityKernel (chamberVolume n) _ ∘ₖ densityKernel (chamberVolume n) _ =
    densityKernel (chamberVolume n) _
  rw [densityKernel_comp (chamberVolume n) (chamberVolume n)
    (measurable_gaussianKMPositive_density n s) (measurable_gaussianKMPositive_density n t)]
  congr 1
  funext x z
  exact lintegral_gaussianKM_density_comp n x z hs ht

/-- The actual analytic Gaussian determinant family, completed by the identity
kernel at variance zero. -/
def gaussianKM (n : ℕ) (v : ℝ≥0) : Kernel (StrictY n) (StrictY n) :=
  if v = 0 then Kernel.id else gaussianKMPositive n v

@[simp] theorem gaussianKM_zero (n : ℕ) : gaussianKM n 0 = Kernel.id := by
  simp [gaussianKM]

theorem gaussianKM_of_ne_zero (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianKM n v = gaussianKMPositive n v := ite_eq_right hv

/-- The actual kernels have subprobability mass at every nonnegative time. -/
theorem gaussianKM_apply_univ_le_one (n : ℕ) (v : ℝ≥0) (x : StrictY n) :
    gaussianKM n v x Set.univ ≤ 1 := by
  by_cases hv : v = 0
  · subst v
    simp [Kernel.id_apply]
  · rw [gaussianKM_of_ne_zero n hv]
    exact gaussianKMPositive_apply_univ_le_one n hv x

instance isFiniteKernel_gaussianKM (n : ℕ) (v : ℝ≥0) : IsFiniteKernel (gaussianKM n v) :=
  ⟨⟨1, by simp, gaussianKM_apply_univ_le_one n v⟩⟩

instance isSFiniteKernel_gaussianKM (n : ℕ) (v : ℝ≥0) : IsSFiniteKernel (gaussianKM n v) := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianKM_zero]
    infer_instance
  · rw [gaussianKM_of_ne_zero n hv]
    infer_instance

/-- The actual analytic Gaussian determinant kernels form a semigroup at all
nonnegative variances. -/
theorem gaussianKM_add (n : ℕ) (s t : ℝ≥0) :
    gaussianKM n (s + t) = gaussianKM n t ∘ₖ gaussianKM n s := by
  by_cases hs : s = 0
  · subst s
    simp
  by_cases ht : t = 0
  · subst t
    simp
  have hsum : s + t ≠ 0 := by positivity
  rw [gaussianKM_of_ne_zero n hs, gaussianKM_of_ne_zero n ht, gaussianKM_of_ne_zero n hsum]
  exact (gaussianKMPositive_comp n hs ht).symm

/-- The actual Vandermonde eigenrelation holds at every nonnegative time. -/
theorem gaussianKM_vandermonde_eigen (n : ℕ) (v : ℝ≥0) (x : StrictY n) :
    (∫⁻ y, chamberVandermonde n y ∂gaussianKM n v x) = chamberVandermonde n x := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianKM_zero, Kernel.lintegral_id' (measurable_chamberVandermonde n)]
  · rw [gaussianKM_of_ne_zero n hv]
    exact gaussianKMPositive_vandermonde_eigen n hv x

/-- The actual analytic Vandermonde h-transform at every nonnegative time. -/
def gaussianDyson (n : ℕ) (v : ℝ≥0) : Kernel (StrictY n) (StrictY n) :=
  hTransform (gaussianKM n v) 1 (chamberVandermonde n)

@[simp] theorem gaussianDyson_zero (n : ℕ) : gaussianDyson n 0 = Kernel.id := by
  unfold gaussianDyson
  simpa only [gaussianKM_zero] using
    hTransform_id (measurable_chamberVandermonde n) (chamberVandermonde_pos_finite n)

theorem gaussianDyson_of_ne_zero (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianDyson n v = gaussianDysonPositive n v := by
  unfold gaussianDyson gaussianDysonPositive
  simp only [gaussianKM_of_ne_zero n hv]

instance isMarkovKernel_gaussianDyson (n : ℕ) (v : ℝ≥0) :
    IsMarkovKernel (gaussianDyson n v) := by
  apply isMarkovKernel_hTransform_of_eigen (gaussianKM n v)
    (measurable_chamberVandermonde n) (chamberVandermonde_pos_finite n) (by simp)
  intro x
  simpa only [one_mul] using gaussianKM_vandermonde_eigen n v x

/-- The actual analytic Vandermonde-transformed kernels form a Markov
semigroup. This is not an SDE or pathwise-process identification. -/
theorem gaussianDyson_add (n : ℕ) (s t : ℝ≥0) :
    gaussianDyson n (s + t) = gaussianDyson n t ∘ₖ gaussianDyson n s := by
  unfold gaussianDyson
  simpa only [one_mul, ← gaussianKM_add n s t] using
    hTransform_comp (gaussianKM n s) (gaussianKM n t)
      (measurable_chamberVandermonde n) (chamberVandermonde_pos_finite n) 1 1 (by simp)

end InterlacingDiffusions
