module

public import OrbitalBeta.Boundary.ConditionalArrayLaw
public import OrbitalBeta.Boundary.OrbitalLimitExtremality
public import OrbitalBeta.Foundations.ConditionalKernelIdempotence

/-! Actual abstract extremal decomposition of every coherent law by its raw
tail conditional laws. The construction is independent of the Omega
classification and applies to every theta, including infinity. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

theorem tailConditionalArrayLaw_ae_self (M : Draft.Law) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      ∀ᵐ b ∂(tailConditionalArrayLaw M a : Measure Draft.Array),
        tailConditionalArrayLaw M b = tailConditionalArrayLaw M a := by
  have h := ae_condExpKernel_ae_eq_self (M : Measure Draft.Array) arrayTailSigma arrayTailSigma_le_array
  filter_upwards [h] with a ha
  filter_upwards [ha] with b hb
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [tailConditionalArrayLaw, tailConditionalArrayKernel,
    Measure.coe_toProbabilityMeasure] using hb

 
theorem extremal_tailConditionalArrayLaw_ae (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Extremal (dixonAnderson θ) (tailConditionalArrayLaw M a) := by
  have hlim := coherent_orbitalPrefixLaw_ae_tendsto_conditional θ M hM
  have hinner : ∀ᵐ a ∂(M : Measure Draft.Array),
      ∀ᵐ b ∂(tailConditionalArrayLaw M a : Measure Draft.Array), ∀ k,
        Tendsto (fun n => orbitalPrefixLaw θ k n b) atTop
          (𝓝 (arrayPrefixLaw (tailConditionalArrayLaw M b) k)) := by
    have hcomp : ∀ᵐ b ∂tailConditionalArrayKernel M ∘ₘ
        (M : Measure Draft.Array).trim arrayTailSigma_le_array, ∀ k,
        Tendsto (fun n => orbitalPrefixLaw θ k n b) atTop
          (𝓝 (arrayPrefixLaw (tailConditionalArrayLaw M b) k)) := by
      rwa [tailConditionalArrayKernel_comp_trim M]
    exact ae_of_ae_trim arrayTailSigma_le_array (Measure.ae_ae_of_ae_comp hcomp)
  filter_upwards [coherent_tailConditionalArrayLaw_ae θ M hM, hinner,
    tailConditionalArrayLaw_ae_self M] with a hcoh hla hself
  apply extremal_of_orbitalPrefixLaw_ae_tendsto θ _ hcoh
  filter_upwards [hla,hself] with b hb heq
  simpa only [heq] using hb

/-- A measurable actual barycentric decomposition into extremal coherent
laws, before identifying the abstract boundary with Omega. -/
theorem coherent_extremal_decomposition (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) :
    ∃ Q : Draft.Array → Draft.Law, Measurable Q ∧
      (∀ᵐ a ∂(M : Measure Draft.Array), Extremal (dixonAnderson θ) (Q a)) ∧
      ∀ E : Set Draft.Array, MeasurableSet E →
        (M : Measure Draft.Array) E =
          ∫⁻ a, (Q a : Measure Draft.Array) E ∂(M : Measure Draft.Array) :=
  ⟨tailConditionalArrayLaw M, measurable_tailConditionalArrayLaw M,
    extremal_tailConditionalArrayLaw_ae θ M hM, tailConditionalArrayLaw_mixture_formula M⟩

end OrbitalBeta
