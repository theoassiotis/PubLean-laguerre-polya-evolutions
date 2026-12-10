module

public import OrbitalBeta.Boundary.ConditionalBottomLaw
public import OrbitalBeta.Boundary.ExtremalOrbitalLimit
public import OrbitalBeta.Foundations.RandomWeakConvergence
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! Regular conditional array laws on the raw tail sigma algebra and the
almost-sure finite-prefix orbital approximation for arbitrary coherent laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Regular conditional law of the entire array given its raw full tail.
Only the output array space is required to be standard Borel. -/
def tailConditionalArrayKernel (M : Draft.Law) :
    @Kernel Draft.Array Draft.Array arrayTailSigma inferInstance :=
  condExpKernel (M : Measure Draft.Array) arrayTailSigma

instance tailConditionalArrayKernel_isMarkov (M : Draft.Law) :
    IsMarkovKernel (tailConditionalArrayKernel M) := by
  unfold tailConditionalArrayKernel
  infer_instance

/-- The probability-measure-valued version of the regular conditional array kernel. -/
def tailConditionalArrayLaw (M : Draft.Law) (a : Draft.Array) : Draft.Law :=
  (tailConditionalArrayKernel M a).toProbabilityMeasure

theorem measurable_tailConditionalArrayLaw_tail (M : Draft.Law) :
    @Measurable Draft.Array Draft.Law arrayTailSigma inferInstance (tailConditionalArrayLaw M) :=
  (tailConditionalArrayKernel M).measurable.subtype_mk

theorem measurable_tailConditionalArrayLaw (M : Draft.Law) :
    Measurable (tailConditionalArrayLaw M) :=
  (measurable_tailConditionalArrayLaw_tail M).mono arrayTailSigma_le_array le_rfl

theorem measurable_tailConditionalArrayKernel_event (M : Draft.Law)
    {E : Set Draft.Array} (hE : MeasurableSet E) :
    @Measurable Draft.Array ℝ≥0∞ arrayTailSigma inferInstance
      (fun a => tailConditionalArrayKernel M a E) :=
  (tailConditionalArrayKernel M).measurable_coe hE

theorem tailConditionalArrayKernel_eq_condExpKernel (M : Draft.Law) :
    tailConditionalArrayKernel M = condExpKernel (M : Measure Draft.Array) arrayTailSigma := rfl

/-- Barycenter identity in the exact conditioning sigma algebra. -/
theorem tailConditionalArrayKernel_comp_trim (M : Draft.Law) :
    tailConditionalArrayKernel M ∘ₘ (M : Measure Draft.Array).trim arrayTailSigma_le_array =
      (M : Measure Draft.Array) := by
  rw [tailConditionalArrayKernel_eq_condExpKernel]
  exact condExpKernel_comp_trim arrayTailSigma_le_array

/-- The eventwise conditional mixture reproduces the original law, with the
mixing integral taken in the ambient array space. -/
theorem tailConditionalArrayLaw_mixture_formula (M : Draft.Law)
    (E : Set Draft.Array) (hE : MeasurableSet E) :
    (M : Measure Draft.Array) E =
      ∫⁻ a, (tailConditionalArrayLaw M a : Measure Draft.Array) E ∂(M : Measure Draft.Array) := by
  have h := congrArg (fun ρ : Measure Draft.Array => ρ E)
    (tailConditionalArrayKernel_comp_trim M)
  rw [Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_trim arrayTailSigma_le_array
      ((tailConditionalArrayKernel M).measurable_coe hE)] at h
  simpa only [tailConditionalArrayLaw, Measure.coe_toProbabilityMeasure] using h.symm

/-- Restricting to a raw-tail event commutes with the conditional mixture. -/
theorem tailConditionalArrayKernel_comp_trim_restrict (M : Draft.Law)
    (E : Set Draft.Array) (hE : @MeasurableSet Draft.Array arrayTailSigma E) :
    tailConditionalArrayKernel M ∘ₘ
        ((M : Measure Draft.Array).trim arrayTailSigma_le_array).restrict E =
      (M : Measure Draft.Array).restrict E := by
  have hdiag : @Measurable Draft.Array (Draft.Array × Draft.Array) inferInstance
      (arrayTailSigma.prod inferInstance) Function.diag :=
    (measurable_id'' arrayTailSigma_le_array).prodMk measurable_id
  ext F hF
  rw [Measure.bind_apply hF (Kernel.aemeasurable _),
    ← Measure.compProd_apply_prod hE hF, tailConditionalArrayKernel_eq_condExpKernel,
    compProd_trim_condExpKernel arrayTailSigma_le_array,
    Measure.map_apply hdiag (hE.prod hF), Measure.restrict_apply hF]
  congr 1
  ext a
  simp only [Function.diag, mem_preimage, mem_prod, mem_inter_iff]
  tauto

/-- The conditional array law represents every integrable conditional expectation. -/
theorem condExp_eq_integral_tailConditionalArrayLaw (M : Draft.Law)
    {f : Draft.Array → ℝ} (hf : Integrable f (M : Measure Draft.Array)) :
    (M : Measure Draft.Array)[f | arrayTailSigma] =ᵐ[(M : Measure Draft.Array)]
      fun a => ∫ b, f b ∂(tailConditionalArrayLaw M a : Measure Draft.Array) := by
  simpa only [tailConditionalArrayLaw, Measure.coe_toProbabilityMeasure,
    tailConditionalArrayKernel_eq_condExpKernel] using
    (condExp_ae_eq_integral_condExpKernel arrayTailSigma_le_array hf)

/-- Every bounded continuous finite-prefix observable has its actual orbital
integrals converging to the corresponding integral under the conditional law. -/
theorem coherent_orbitalPrefixIntegral_ae_tendsto_conditional
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M)
    (k : ℕ) (f : OrbitalPrefix (k+1) →ᵇ ℝ) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => ∫ p, f p ∂(orbitalPrefixLaw θ k n a : Measure (OrbitalPrefix (k+1))))
        atTop (𝓝 (∫ p, f p ∂(arrayPrefixLaw (tailConditionalArrayLaw M a) k :
          Measure (OrbitalPrefix (k+1))))) := by
  have hX := memLp_two_prefix_observable M k f f.continuous.measurable ‖f‖
    (fun p => f.norm_coe_le_norm p)
  have hlim := ae_tendsto_condExp_iInf (M : Measure Draft.Array) tailSigma
    tailSigma_le_array tailSigma_antitone hX
  have hce := dixonAnderson_condExp_prefix_ae_all θ M hM k f f.continuous.measurable
    ‖f‖ (fun p => f.norm_coe_le_norm p)
  have htail := condExp_eq_integral_tailConditionalArrayLaw M
    (hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hidx : Tendsto (fun n : ℕ => k+n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  filter_upwards [hlim, hce, htail] with a ha hca hta
  have ht := ha.comp hidx
  rw [show (⨅ n, tailSigma n) = arrayTailSigma from rfl, hta] at ht
  rw [integral_arrayPrefixLaw _ _ f f.continuous.measurable]
  convert ht using 1
  funext n
  rw [integral_orbitalPrefixLaw θ k n a f f.continuous.measurable]
  exact (hca (k+n) (Nat.le_add_right k n)).symm

/-- Full-sequence weak orbital convergence to the random conditional law at one prefix size. -/
theorem coherent_orbitalPrefixLaw_ae_tendsto_conditional_fixed
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M) (k : ℕ) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop
        (𝓝 (arrayPrefixLaw (tailConditionalArrayLaw M a) k)) := by
  apply ae_tendsto_probabilityMeasure_random_of_forall_integral_separable
  exact coherent_orbitalPrefixIntegral_ae_tendsto_conditional θ M hM k

/-- Almost every array has orbital approximation to its conditional array law,
simultaneously at every finite prefix size. No extremality premise is used. -/
theorem coherent_orbitalPrefixLaw_ae_tendsto_conditional
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), ∀ k : ℕ,
      Tendsto (fun n => orbitalPrefixLaw θ k n a) atTop
        (𝓝 (arrayPrefixLaw (tailConditionalArrayLaw M a) k)) :=
  ae_all_iff.mpr fun k => coherent_orbitalPrefixLaw_ae_tendsto_conditional_fixed θ M hM k

/-- Conditioning on the full tail preserves the exact finite orbital product
factorization. The kernel equality has one common exceptional set for all
measurable prefix events, by countable generation of the output sigma algebra. -/
theorem coherent_tailConditionalArrayKernel_prefix_ae
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M) (N : ℕ) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Measure.map (arrayPrefix N) (tailConditionalArrayKernel M a) =
        finiteOrbital (dixonAnderson θ) N ∘ₘ
          Measure.map (fun b : Draft.Array => b N) (tailConditionalArrayKernel M a) := by
  let Q := tailConditionalArrayKernel M
  let μt := (M : Measure Draft.Array).trim arrayTailSigma_le_array
  let κ : @Kernel Draft.Array (OrbitalPrefix (N+1)) arrayTailSigma inferInstance :=
    Q.map (arrayPrefix N)
  let η : @Kernel Draft.Array (OrbitalPrefix (N+1)) arrayTailSigma inferInstance :=
    finiteOrbital (dixonAnderson θ) N ∘ₖ Q.map (fun b : Draft.Array => b N)
  have hrestrict (E : Set Draft.Array) (hE : @MeasurableSet Draft.Array arrayTailSigma E) :
      κ ∘ₘ μt.restrict E = η ∘ₘ μt.restrict E := by
    dsimp only [κ, η]
    rw [← Measure.map_comp _ Q (measurable_arrayPrefix N), ← Measure.comp_assoc,
      ← Measure.map_comp _ Q (measurable_pi_apply N)]
    change Measure.map (arrayPrefix N) (tailConditionalArrayKernel M ∘ₘ μt.restrict E) =
      finiteOrbital (dixonAnderson θ) N ∘ₘ Measure.map (fun b : Draft.Array => b N)
        (tailConditionalArrayKernel M ∘ₘ μt.restrict E)
    rw [show tailConditionalArrayKernel M ∘ₘ μt.restrict E =
      (M : Measure Draft.Array).restrict E from
      tailConditionalArrayKernel_comp_trim_restrict M E hE]
    exact coherent_finiteOrbital_restrict _ M hM N E ((iInf_le tailSigma N) E hE)
  have heq : κ =ᵐ[μt] η := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro E F hE hF
    rw [Measure.compProd_apply_prod hE hF, Measure.compProd_apply_prod hE hF]
    have h := congrArg (fun ρ : Measure (OrbitalPrefix (N+1)) => ρ F) (hrestrict E hE)
    simpa only [Measure.bind_apply hF (Kernel.aemeasurable _)] using h
  have heq' := ae_of_ae_trim arrayTailSigma_le_array heq
  filter_upwards [heq'] with a ha
  change κ a = η a at ha
  simpa only [κ, η, Q, Kernel.map_apply _ (measurable_arrayPrefix N),
    Kernel.comp_apply, Kernel.map_apply _ (measurable_pi_apply N)] using ha



theorem coherent_of_finiteOrbital_prefix (θ : Theta) (P : Draft.Law)
    (hP : ∀ N, Measure.map (arrayPrefix N) (P : Measure Draft.Array) =
      finiteOrbital (dixonAnderson θ) N ∘ₘ
        Measure.map (fun b : Draft.Array => b N) (P : Measure Draft.Array)) :
    Coherent (dixonAnderson θ) P := by
  have hback : BackwardMarginals (dixonAnderson θ) (lawRowMarginals P) := by
    intro n
    change Measure.map (fun b : Draft.Array => b n) (P : Measure Draft.Array) =
      dixonAnderson θ n ∘ₘ
        Measure.map (fun b : Draft.Array => b (n+1)) (P : Measure Draft.Array)
    have hf : Measurable (fun p : OrbitalPrefix (n+2) => p.1.2) :=
      measurable_snd.comp measurable_fst
    have h := congrArg (Measure.map (fun p : OrbitalPrefix (n+2) => p.1.2)) (hP (n+1))
    rw [Measure.map_map hf (measurable_arrayPrefix (n+1)),
      Measure.map_comp _ _ hf,
      finiteOrbital_predecessor] at h
    simpa only [Function.comp_def, arrayPrefix_lower, arrayPrefix_top] using h
  have heq : P = orbitalBetaExtension θ (lawRowMarginals P) :=
    orbitalBetaExtension_unique_prefix θ (lawRowMarginals P) hback P hP
  rw [heq]
  exact orbitalBetaExtension_coherent θ (lawRowMarginals P) hback

/-- Almost every regular conditional array law is itself coherent. -/
theorem coherent_tailConditionalArrayLaw_ae
    (θ : Theta) (M : Draft.Law) (hM : Coherent (dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Coherent (dixonAnderson θ) (tailConditionalArrayLaw M a) := by
  have hall := ae_all_iff.mpr (coherent_tailConditionalArrayKernel_prefix_ae θ M hM)
  filter_upwards [hall] with a ha
  apply coherent_of_finiteOrbital_prefix θ (tailConditionalArrayLaw M a)
  simpa only [tailConditionalArrayLaw, Measure.coe_toProbabilityMeasure] using ha

end OrbitalBeta
