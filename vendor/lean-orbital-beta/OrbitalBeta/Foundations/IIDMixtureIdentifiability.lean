module

public import OrbitalBeta.Foundations.ConditionalKernelIdempotence
public import OrbitalBeta.Foundations.DiagonalKernel
public import OrbitalBeta.Foundations.DiagonalIdentifiability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Variance

/-! A mixture of two conditionally iid observations can equal a fixed iid
law only when the component law is almost surely that fixed law. This
bounded two-coordinate argument requires no structure on the mixing
space beyond its existing measurable space. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal ProbabilityTheory
namespace OrbitalBeta.Foundations
open Draft

/-- Product-mixture equality forces equality on each measurable event,
by its first and second moments under the mixing measure. -/
theorem ae_kernel_apply_eq_of_iid_mixture_eq
    {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (κ : Kernel S Y) [IsMarkovKernel κ]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (h : (κ ×ₖ κ) ∘ₘ ν = μ.prod μ)
    (E : Set Y) (hE : MeasurableSet E) :
    ∀ᵐ s ∂ν, κ s E = μ E := by
  have hrect (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (∫⁻ s, κ s A * κ s B ∂ν) = μ A * μ B := by
    have he := congrArg (fun ρ : Measure (Y × Y) => ρ (A ×ˢ B)) h
    rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _), Measure.prod_prod] at he
    simpa only [Kernel.prod_apply_prod] using he
  have hfirst : (∫⁻ s, κ s E ∂ν) = μ E := by
    simpa only [measure_univ, mul_one] using hrect E univ hE MeasurableSet.univ
  have hsecond : (∫⁻ s, κ s E * κ s E ∂ν) = μ E * μ E := hrect E E hE hE
  let q : S → ℝ := fun s => (κ s E).toReal
  have hqm : Measurable q := (κ.measurable_coe hE).ennreal_toReal
  have hqLp : MemLp q 2 ν := by
    apply MemLp.of_bound hqm.aestronglyMeasurable 1
    filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  have hqfirst : (∫ s, q s ∂ν) = (μ E).toReal := by
    change (∫ s, (κ s E).toReal ∂ν) = _
    rw [integral_toReal (κ.measurable_coe hE).aemeasurable
      (ae_of_all _ fun s => measure_lt_top (κ s) E), hfirst]
  have hqsecond : (∫ s, (q s)^2 ∂ν) = ((μ E).toReal)^2 := by
    simp only [q, pow_two, ← ENNReal.toReal_mul]
    have hmul : AEMeasurable (fun s => κ s E * κ s E) ν :=
      ((κ.measurable_coe hE).aemeasurable).mul ((κ.measurable_coe hE).aemeasurable)
    rw [integral_toReal hmul
      (ae_of_all _ fun s => ENNReal.mul_lt_top (measure_lt_top (κ s) E)
        (measure_lt_top (κ s) E)), hsecond]
  have hvar : variance q ν = 0 := by
    rw [variance_eq_sub hqLp]
    change (∫ s, (q s)^2 ∂ν) - (∫ s, q s ∂ν)^2 = 0
    rw [hqfirst, hqsecond, sub_self]
  filter_upwards [ae_eq_integral_of_variance_eq_zero hqLp hvar] with s hs
  have hreal : (κ s E).toReal = (μ E).toReal := hs.trans hqfirst
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ E) (measure_ne_top _ E)).mp hreal

/-- A countable generating sigma algebra supplies one exceptional set on
which all component measures equal the fixed law. No standard-Borel
assumption is needed on either the source or the law space. -/
theorem ae_kernel_eq_of_iid_mixture_eq
    {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y] [CountablyGenerated Y]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (κ : Kernel S Y) [IsMarkovKernel κ]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (h : (κ ×ₖ κ) ∘ₘ ν = μ.prod μ) :
    ∀ᵐ s ∂ν, κ s = μ := by
  obtain ⟨T, hTc, hTpi, hTgen, hTm⟩ := exists_countable_measurable_piSystem Y
  have hall : ∀ᵐ s ∂ν, ∀ E ∈ T, κ s E = μ E :=
    (eventually_countable_ball hTc).mpr fun E hE =>
      ae_kernel_apply_eq_of_iid_mixture_eq ν κ μ h E (hTm E hE)
  filter_upwards [hall] with s hs
  exact ext_of_generate_finite T hTgen hTpi hs (by simp only [measure_univ])

/-- If the component kernel is injective, two-coordinate iid mixture
equality determines the mixing measure itself. -/
theorem eq_dirac_of_iid_mixture_eq
    {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y] [CountablyGenerated Y]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (κ : Kernel S Y) [IsMarkovKernel κ] (hκ : Function.Injective κ) (s₀ : S)
    (h : (κ ×ₖ κ) ∘ₘ ν = (κ s₀).prod (κ s₀)) :
    ν = Measure.dirac s₀ := by
  have he : (fun s : S => s) =ᵐ[ν] (fun _ => s₀) :=
    (ae_kernel_eq_of_iid_mixture_eq ν κ (κ s₀) h).mono fun _ hs => hκ hs
  have hmap : Measure.map (id : S → S) ν = Measure.map (fun _ : S => s₀) ν :=
    Measure.map_congr he
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using hmap

/-- Actual finite-theta diagonal laws are injective, so their two-iid
mixtures already identify a point-mass boundary parameter law. -/
theorem eq_dirac_of_finiteDiagonalKernel_iid_mixture_eq
    (t : Draft.PositiveTheta) (ν : Measure Draft.Omega) [IsProbabilityMeasure ν]
    (ω : Draft.Omega)
    (h : (finiteDiagonalKernel t ×ₖ finiteDiagonalKernel t) ∘ₘ ν =
      (finiteDiagonalLaw t ω).prod (finiteDiagonalLaw t ω)) :
    ν = Measure.dirac ω := by
  have hinj : Function.Injective (finiteDiagonalKernel t) := by
    intro η ξ hηξ
    apply finiteDiagonalLaw_injective t
    simpa only [finiteDiagonalKernel_apply] using hηξ
  exact eq_dirac_of_iid_mixture_eq ν (finiteDiagonalKernel t) hinj ω
    (by simpa only [finiteDiagonalKernel_apply] using h)

end OrbitalBeta.Foundations
