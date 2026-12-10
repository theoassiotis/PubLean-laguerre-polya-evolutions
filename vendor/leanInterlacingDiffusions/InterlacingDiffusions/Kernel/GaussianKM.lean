module

public import InterlacingDiffusions.BrownianLive
public import InterlacingDiffusions.Analysis.GaussianDeterminantPositive
public import InterlacingDiffusions.Analysis.GaussianDeterminantMass
public import InterlacingDiffusions.Kernel.HTransform

/-! Actual positive-time Gaussian determinant kernels on the strict chamber.
These analytic kernels are not identified here with a killed stochastic process. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions

/-- Coordinate Lebesgue measure on the actual strict chamber subtype. -/
def chamberVolume (n : ℕ) : Measure (StrictY n) :=
  (volume : Measure (Fin n → ℝ)).comap ((↑) : StrictY n → (Fin n → ℝ))

theorem chamberVolume_map (n : ℕ) :
    (chamberVolume n).map ((↑) : StrictY n → (Fin n → ℝ)) =
      volume.restrict (strictChamber n) := by
  rw [chamberVolume, (strictYEmbedding n).map_comap, Subtype.range_coe]

instance sigmaFinite_chamberVolume (n : ℕ) : SigmaFinite (chamberVolume n) := by
  apply SigmaFinite.of_map (chamberVolume n) measurable_subtype_coe.aemeasurable
  rw [chamberVolume_map]
  infer_instance

theorem lintegral_chamberVolume (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ y : StrictY n, f y.val ∂chamberVolume n) =
      ∫⁻ y in strictChamber n, f y :=
  lintegral_subtype_comap (measurableSet_strictChamber n) f

theorem integral_chamberVolume (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (∫ y : StrictY n, f y.val ∂chamberVolume n) =
      ∫ y in strictChamber n, f y :=
  integral_subtype_comap (measurableSet_strictChamber n) f

theorem integrable_chamberVolume {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f (strictChamber n) volume) :
    Integrable (fun y : StrictY n => f y.val) (chamberVolume n) := by
  have hm : Integrable f ((chamberVolume n).map ((↑) : StrictY n → (Fin n → ℝ))) := by
    rw [chamberVolume_map]
    exact hf
  exact hm.comp_measurable measurable_subtype_coe

/-- The actual Gaussian determinant density relative to chamber Lebesgue measure.
The transition-law interpretation is reserved for strictly positive variance. -/
def gaussianKMPositive (n : ℕ) (v : ℝ≥0) : Kernel (StrictY n) (StrictY n) :=
  Kernel.withDensity (Kernel.const (StrictY n) (chamberVolume n))
    (fun x y => ENNReal.ofReal
      (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val))

theorem measurable_gaussianKMPositive_density (n : ℕ) (v : ℝ≥0) :
    Measurable (Function.uncurry (fun x y : StrictY n => ENNReal.ofReal
      (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val))) := by
  change Measurable (fun p : StrictY n × StrictY n => ENNReal.ofReal
    (determinantKernel (fun a b => gaussianPDFReal a v b) p.1.val p.2.val))
  apply Measurable.ennreal_ofReal
  unfold determinantKernel
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_fun_prod
  intro i _
  have hfirst : Measurable (fun p : StrictY n × StrictY n => p.1.val (σ i)) :=
    (measurable_pi_apply (σ i)).comp (measurable_subtype_coe.comp measurable_fst)
  have hsecond : Measurable (fun p : StrictY n × StrictY n => p.2.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  unfold gaussianPDFReal
  exact measurable_const.mul ((((hsecond.sub hfirst).pow_const 2).neg).div_const _).exp

theorem gaussianKMPositive_apply (n : ℕ) (v : ℝ≥0) (x : StrictY n) :
    gaussianKMPositive n v x = (chamberVolume n).withDensity (fun y => ENNReal.ofReal
      (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val)) := by
  rw [gaussianKMPositive, Kernel.withDensity_apply _ (measurable_gaussianKMPositive_density n v)]
  rfl

theorem gaussianKMPositive_apply_set (n : ℕ) (v : ℝ≥0) (x : StrictY n) (s : Set (StrictY n)) :
    gaussianKMPositive n v x s = ∫⁻ y in s, ENNReal.ofReal
      (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val) ∂chamberVolume n := by
  rw [gaussianKMPositive_apply, withDensity_apply']

instance isSFiniteKernel_gaussianKMPositive (n : ℕ) (v : ℝ≥0) :
    IsSFiniteKernel (gaussianKMPositive n v) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  exact ENNReal.ofReal_ne_top

/-- The actual Gaussian determinant kernel has mass at most one at positive time. -/
theorem gaussianKMPositive_apply_univ_le_one (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : StrictY n) : gaussianKMPositive n v x Set.univ ≤ 1 := by
  rw [gaussianKMPositive_apply_set, setLIntegral_univ,
    lintegral_chamberVolume n (fun y => ENNReal.ofReal
      (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y))]
  have hnn : 0 ≤ᵐ[volume.restrict (strictChamber n)]
      determinantKernel (fun a b => gaussianPDFReal a v b) x.val := by
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
    exact gaussian_determinant_nonneg x.val y v x.property.monotone hy.monotone
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_gaussian_determinant x.val v) hnn]
  exact (ENNReal.ofReal_le_ofReal (integral_gaussian_determinant_le_one x.val hv)).trans_eq
    ENNReal.ofReal_one

theorem isFiniteKernel_gaussianKMPositive (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsFiniteKernel (gaussianKMPositive n v) :=
  ⟨⟨1, by simp, gaussianKMPositive_apply_univ_le_one n hv⟩⟩

/-- The actual chamber Vandermonde weight for the Gaussian h-transform. -/
def chamberVandermonde (n : ℕ) (x : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (vandermonde x.val)

theorem measurable_chamberVandermonde (n : ℕ) : Measurable (chamberVandermonde n) :=
  (continuous_vandermonde.measurable.comp measurable_subtype_coe).ennreal_ofReal

theorem chamberVandermonde_pos_finite (n : ℕ) (x : StrictY n) :
    0 < chamberVandermonde n x ∧ chamberVandermonde n x < ⊤ := by
  exact ⟨ENNReal.ofReal_pos.mpr (vandermonde_pos x.property), ENNReal.ofReal_lt_top⟩

/-- The actual Vandermonde eigenintegral for the positive-time Gaussian kernel. -/
theorem gaussianKMPositive_vandermonde_eigen (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : StrictY n) :
    (∫⁻ y, chamberVandermonde n y ∂gaussianKMPositive n v x) = chamberVandermonde n x := by
  change (∫⁻ y, chamberVandermonde n y ∂Kernel.withDensity
    (Kernel.const (StrictY n) (chamberVolume n)) _ x) = _
  rw [Kernel.lintegral_withDensity _ (measurable_gaussianKMPositive_density n v) x
    (measurable_chamberVandermonde n)]
  change (∫⁻ y : StrictY n,
    ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val) *
      ENNReal.ofReal (vandermonde y.val) ∂chamberVolume n) = _
  rw [lintegral_chamberVolume n (fun y =>
    ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y) *
      ENNReal.ofReal (vandermonde y))]
  have hnn : 0 ≤ᵐ[volume.restrict (strictChamber n)] (fun y =>
      determinantKernel (fun a b => gaussianPDFReal a v b) x.val y * vandermonde y) := by
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
    exact mul_nonneg (gaussian_determinant_nonneg x.val y v x.property.monotone hy.monotone)
      (vandermonde_pos hy).le
  have heq : (fun y =>
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y) *
        ENNReal.ofReal (vandermonde y)) =ᵐ[volume.restrict (strictChamber n)]
      (fun y => ENNReal.ofReal
        (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y * vandermonde y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
    exact (ENNReal.ofReal_mul
      (gaussian_determinant_nonneg x.val y v x.property.monotone hy.monotone)).symm
  rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_gaussian_determinant_vandermonde x.val hv) hnn,
    integral_gaussian_determinant_vandermonde x.val hv]
  rfl

/-- The unit-eigenvalue Vandermonde h-transform of the actual Gaussian kernel. -/
def gaussianDysonPositive (n : ℕ) (v : ℝ≥0) : Kernel (StrictY n) (StrictY n) :=
  hTransform (gaussianKMPositive n v) 1 (chamberVandermonde n)

theorem isMarkovKernel_gaussianDysonPositive (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (gaussianDysonPositive n v) := by
  apply isMarkovKernel_hTransform_of_eigen (gaussianKMPositive n v)
    (measurable_chamberVandermonde n) (chamberVandermonde_pos_finite n)
    (by simp)
  intro x
  simpa using gaussianKMPositive_vandermonde_eigen n hv x

end InterlacingDiffusions
