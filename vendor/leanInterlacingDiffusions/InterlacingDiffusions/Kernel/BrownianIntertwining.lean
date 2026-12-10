module

public import InterlacingDiffusions.Analysis.BrownianIntertwining
public import InterlacingDiffusions.Kernel.BrownianDensity

/-! Actual adjacent-level Brownian Gaussian/Vandermonde kernel intertwining.
This is a kernel identity, with no identification of a reflected SDE. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InterlacingDiffusions

private theorem monotone_of_mem_inverseFibre {n : ℕ} (z : Fin n → ℝ)
    {xp : Fin (n + 1) → ℝ} (hxp : xp ∈ inverseFibre z) : Monotone xp := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact (hxp i).1.trans (hxp i).2

private theorem lintegral_chamberVolume_indicator {k : ℕ}
    (S : Set (Fin k → ℝ)) (hS : MeasurableSet S)
    (hmon : ∀ y ∈ S, Monotone y) (f : (Fin k → ℝ) → ℝ≥0∞) :
    (∫⁻ y : StrictY k, S.indicator f y.val ∂chamberVolume k) = ∫⁻ y in S, f y := by
  have hae : ∀ᵐ y : Fin k → ℝ ∂volume.restrict S, y ∈ strictChamber k := by
    filter_upwards [ae_restrict_of_ae (ae_injective_tuple volume k), ae_restrict_mem hS]
      with y hinj hy
    exact (hmon y hy).strictMono_of_injective hinj
  rw [lintegral_chamberVolume k (S.indicator f), lintegral_indicator hS,
    Measure.restrict_comm hS, Measure.restrict_eq_self_of_ae_mem hae]

/-- The actual lower-level convolution against the unnormalized Brownian link. -/
private theorem lower_base_density_integral (n : ℕ) (x : StrictX n) (z : StrictY n) (v : ℝ≥0) :
    (∫⁻ y : StrictY n, brownianBaseDensity n x y *
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) y.val z.val)
      ∂chamberVolume n) =
      ENNReal.ofReal (n.factorial : ℝ) *
        ENNReal.ofReal (∫ y : Fin n → ℝ in fibre x.val,
          determinantKernel (fun a b => gaussianPDFReal a v b) y z.val) := by
  have hpoint (y : StrictY n) : brownianBaseDensity n x y *
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) y.val z.val) =
      ENNReal.ofReal (n.factorial : ℝ) *
        (fibre x.val).indicator (fun y => ENNReal.ofReal
          (determinantKernel (fun a b => gaussianPDFReal a v b) y z.val)) y.val := by
    by_cases hy : y.val ∈ fibre x.val <;> simp [brownianBaseDensity, hy]
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_chamberVolume_indicator (fibre x.val) (measurableSet_fibre x.val)
      (fun y hy => monotone_of_mem_fibre x.property.monotone hy),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_gaussian_fibre x.val z.val v)]
  filter_upwards [ae_restrict_mem (measurableSet_fibre x.val)] with y hy
  exact gaussian_determinant_nonneg y z.val v
    (monotone_of_mem_fibre x.property.monotone hy) z.property.monotone

/-- The actual upper-level convolution against the inverse interlacing fibre. -/
private theorem upper_base_density_integral (n : ℕ) (x : StrictX n) (z : StrictY n) (v : ℝ≥0) :
    (∫⁻ xp : StrictY (n + 1),
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) x.val xp.val) *
        brownianBaseDensity n xp z ∂chamberVolume (n + 1)) =
      ENNReal.ofReal (n.factorial : ℝ) *
        ENNReal.ofReal (∫ xp : Fin (n + 1) → ℝ in inverseFibre z.val,
          determinantKernel (fun a b => gaussianPDFReal a v b) x.val xp) := by
  have hpoint (xp : StrictY (n + 1)) :
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) x.val xp.val) *
        brownianBaseDensity n xp z = ENNReal.ofReal (n.factorial : ℝ) *
      (inverseFibre z.val).indicator (fun xp => ENNReal.ofReal
        (determinantKernel (fun a b => gaussianPDFReal a v b) x.val xp)) xp.val := by
    have heq : z.val ∈ fibre xp.val ↔ xp.val ∈ inverseFibre z.val := mem_fibre_iff
    by_cases hz : z.val ∈ fibre xp.val
    · simp [brownianBaseDensity, hz, heq.mp hz, mul_comm]
    · simp [brownianBaseDensity, hz, mt heq.mpr hz]
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_chamberVolume_indicator (inverseFibre z.val) (measurableSet_inverseFibre z.val)
      (fun xp hxp => monotone_of_mem_inverseFibre z.val hxp),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_gaussian_inverseFibre x.val z.val v)]
  filter_upwards [ae_restrict_mem (measurableSet_inverseFibre z.val)] with xp hxp
  exact gaussian_determinant_nonneg x.val xp v x.property.monotone
    (monotone_of_mem_inverseFibre z.val hxp)

/-- The actual raw adjacent-level kernel intertwining, before h-transform. -/
theorem brownianBaseLink_gaussianKM_intertwining (n : ℕ) (v : ℝ≥0) :
    brownianBaseLink n ∘ₖ gaussianKM (n + 1) v =
      gaussianKM n v ∘ₖ brownianBaseLink n := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianKM_zero, gaussianKM_zero, Kernel.id_comp]
    exact Kernel.comp_id (brownianBaseLink n)
  rw [gaussianKM_of_ne_zero (n + 1) hv, gaussianKM_of_ne_zero n hv]
  change densityKernel (chamberVolume n) _ ∘ₖ densityKernel (chamberVolume (n + 1)) _ =
    densityKernel (chamberVolume n) _ ∘ₖ densityKernel (chamberVolume n) _
  erw [densityKernel_comp (chamberVolume (n + 1)) (chamberVolume n)
    (measurable_gaussianKMPositive_density (n + 1) v) (measurable_brownianBaseDensity n),
    densityKernel_comp (chamberVolume n) (chamberVolume n)
      (measurable_brownianBaseDensity n) (measurable_gaussianKMPositive_density n v)]
  congr 1
  funext x z
  erw [upper_base_density_integral n x z v, lower_base_density_integral n x z v,
    integral_gaussian_interlacing x.val z.val hv x.property z.property]

set_option backward.isDefEq.respectTransparency false in
/-- Actual adjacent-level intertwining of the analytic Dyson semigroups with
the normalized Brownian interlacing link, at every nonnegative time. -/
theorem brownianLiveKernel_gaussianDyson_intertwining (n : ℕ) (v : ℝ≥0) :
    brownianLiveKernel n ∘ₖ gaussianDyson (n + 1) v =
      gaussianDyson n v ∘ₖ brownianLiveKernel n := by
  rw [brownianLiveKernel_eq_weightedKernel]
  unfold gaussianDyson hTransform
  let P : Kernel (StrictX n) (StrictX n) := gaussianKM (n + 1) v
  let _ : IsSFiniteKernel P := isSFiniteKernel_gaussianKM (n + 1) v
  simp only [inv_one]
  change weightedKernel (brownianBaseLink n) 1 (topVandermonde n) (chamberVandermonde n) ∘ₖ
      weightedKernel P 1 (topVandermonde n) (topVandermonde n) =
    weightedKernel (gaussianKM n v) 1 (chamberVandermonde n) (chamberVandermonde n) ∘ₖ
      weightedKernel (brownianBaseLink n) 1 (topVandermonde n) (chamberVandermonde n)
  exact weightedKernel_intertwining
    (A := StrictX n) (B := StrictY n) P (gaussianKM n v) (brownianBaseLink n) 1
    (measurable_topVandermonde n) (measurable_chamberVandermonde n)
    (fun x => (chamberVandermonde_pos_finite (n + 1) x).1.ne')
    (fun x => (chamberVandermonde_pos_finite (n + 1) x).2.ne)
    (fun y => (chamberVandermonde_pos_finite n y).1.ne')
    (fun y => (chamberVandermonde_pos_finite n y).2.ne)
    (brownianBaseLink_gaussianKM_intertwining n v)

end InterlacingDiffusions
