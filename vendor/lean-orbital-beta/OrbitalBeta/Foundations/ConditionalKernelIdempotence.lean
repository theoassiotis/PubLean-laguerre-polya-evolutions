module

public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.PiSystem

/-! A regular conditional identity kernel is almost surely constant along its
own fibers. The ambient space is countably generated; the conditioning sigma
algebra need not be standard Borel or countably generated. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
namespace OrbitalBeta.Foundations

theorem exists_countable_measurable_piSystem (Ω : Type*) [mΩ : MeasurableSpace Ω]
    [CountablyGenerated Ω] :
    ∃ T : Set (Set Ω), T.Countable ∧ IsPiSystem T ∧
      mΩ = generateFrom T ∧ ∀ E ∈ T, MeasurableSet E := by
  let F : Finset ℕ → Set Ω := fun I => ⋂ n ∈ I, natGeneratingSequence Ω n
  let T := Set.range F
  have hFm (I : Finset ℕ) : MeasurableSet (F I) :=
    MeasurableSet.biInter (Set.to_countable _) (fun n _ => measurableSet_natGeneratingSequence (α := Ω) n)
  have hpi : IsPiSystem T := by
    rintro E ⟨I,rfl⟩ G ⟨J,rfl⟩ _
    refine ⟨I ∪ J, ?_⟩
    ext x
    simp only [F, mem_inter_iff, mem_iInter, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨hI,hJ⟩ i (hi | hj)
      · exact hI i hi
      · exact hJ i hj
  have hgen : mΩ = generateFrom T := by
    apply le_antisymm
    · rw [← generateFrom_natGeneratingSequence Ω]
      apply generateFrom_mono
      rintro E ⟨n,rfl⟩
      refine ⟨{n}, ?_⟩
      simp only [F, Finset.mem_singleton, iInter_iInter_eq_left]
    · apply generateFrom_le
      rintro E ⟨I,rfl⟩
      exact hFm I
  exact ⟨T, Set.countable_range F, hpi, hgen, fun E ⟨I,hI⟩ => hI ▸ hFm I⟩

/-- Every bounded real function measurable in the conditioning algebra is constant
almost surely under the corresponding conditional fiber. -/
theorem ae_condExpKernel_ae_eq_of_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf : @Measurable Ω ℝ m inferInstance f) (C : ℝ) (hbound : ∀ x, |f x| ≤ C) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂condExpKernel (mΩ := mΩ) μ m a, f b = f a := by
  let : MeasurableSpace Ω := mΩ
  have hfa : Measurable f := hf.mono hm le_rfl
  have hfa2 : Measurable (fun x => (f x)^2) := hfa.pow_const 2
  have hC : 0 ≤ C := (abs_nonneg (f (Classical.arbitrary Ω))).trans (hbound _)
  have hInt (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable f ν := by
    exact (integrable_const C).mono' hfa.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hInt2 (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable (fun x => (f x)^2) ν := by
    apply (integrable_const (C^2)).mono' hfa2.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hbound x)
  have h1 : ∀ᵐ a ∂μ, (∫ b, f b ∂condExpKernel μ m a) = f a := by
    have h := condExp_ae_eq_integral_condExpKernel hm (hInt μ)
    rw [condExp_of_stronglyMeasurable hm hf.stronglyMeasurable (hInt μ)] at h
    exact h.symm
  have h2 : ∀ᵐ a ∂μ, (∫ b, (f b)^2 ∂condExpKernel μ m a) = (f a)^2 := by
    have h := condExp_ae_eq_integral_condExpKernel hm (hInt2 μ)
    rw [condExp_of_stronglyMeasurable hm (hf.pow_const 2).stronglyMeasurable (hInt2 μ)] at h
    exact h.symm
  filter_upwards [h1,h2] with a ha1 ha2
  have heq : (fun b => (f b-f a)^2) = (fun b => (f b)^2-(2*f a)*f b+(f a)^2) := by
    funext b
    ring
  have hi : Integrable (fun b => (f b-f a)^2) (condExpKernel μ m a) := by
    rw [heq]
    exact ((hInt2 _).sub ((hInt _).const_mul _)).add (integrable_const _)
  have hzero : (∫ b, (f b-f a)^2 ∂condExpKernel μ m a) = 0 := by
    rw [heq]
    have hadd := integral_add ((hInt2 (condExpKernel μ m a)).sub
      ((hInt (condExpKernel μ m a)).const_mul (2*f a)))
      (integrable_const ((f a)^2))
    have hsub := integral_sub (hInt2 (condExpKernel μ m a))
      ((hInt (condExpKernel μ m a)).const_mul (2*f a))
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_const_mul, ha1, ha2]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun b => sq_nonneg (f b-f a)) hi).mp hzero
  filter_upwards [hae] with b hb
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)

/-- Conditional kernels agree as whole measures along almost every fiber.
The countable ambient generator supplies one common exceptional set. -/
theorem ae_condExpKernel_ae_eq_self {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [CountablyGenerated Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂condExpKernel (mΩ := mΩ) μ m a,
      condExpKernel (mΩ := mΩ) μ m b = condExpKernel (mΩ := mΩ) μ m a := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨T,hTc,hTpi,hTgen,hTm⟩ := exists_countable_measurable_piSystem Ω
  have he (E : Set Ω) (hE : MeasurableSet E) :
      ∀ᵐ a ∂μ, ∀ᵐ b ∂condExpKernel μ m a,
        condExpKernel μ m b E = condExpKernel μ m a E := by
    have hf : Measurable[m] (fun b => (condExpKernel μ m b E).toReal) :=
      (measurable_condExpKernel hE).ennreal_toReal
    filter_upwards [ae_condExpKernel_ae_eq_of_measurable μ m hm hf 1 (fun b => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_le_one)] with a ha
    filter_upwards [ha] with b hb
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ E) (measure_ne_top _ E)).mp hb
  have hall : ∀ᵐ a ∂μ, ∀ E ∈ T, ∀ᵐ b ∂condExpKernel μ m a,
      condExpKernel μ m b E = condExpKernel μ m a E :=
    (eventually_countable_ball hTc).mpr (fun E hE => he E (hTm E hE))
  filter_upwards [hall] with a ha
  filter_upwards [(eventually_countable_ball hTc).mpr ha] with b hb
  exact ext_of_generate_finite T hTgen hTpi hb (by simp only [measure_univ])

end OrbitalBeta.Foundations
