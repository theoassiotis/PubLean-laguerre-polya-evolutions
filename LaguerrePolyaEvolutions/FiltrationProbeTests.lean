module

public import LaguerrePolyaEvolutions.DeterminingMeasures
public import LaguerrePolyaEvolutions.MarkovPathLaw
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The measure-determining step of Proposition 3.5. Equality of the integrals of reciprocal
products on each event of the original filtration identifies the event-restricted terminal
law. Both restricted measures retain the mass of the event, including when that mass is zero. -/

@[expose] public section

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped ProbabilityTheory

namespace LaguerrePolyaEvolutions

private theorem integral_kernel_comp {Ω S 𝕜 : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [RCLike 𝕜] (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : Kernel Ω S) [IsMarkovKernel κ] {f : S → 𝕜} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂(κ ∘ₘ μ)) = ∫ ω, ∫ x, f x ∂(κ ω) ∂μ := by
  rw [← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  apply Measure.integral_compProd
  exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun p => hC p.2)

/-- Equality of rational positive-probe tests on an event identifies the complete
terminal measure, with its event weight and the original initial-time evaluation. -/
theorem positive_terminal_measure_of_probe_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) {X₀ X₁ : Ω → EPlus}
    (h₀ : Measurable X₀) (h₁ : Measurable X₁) (K : Kernel EPlus EPlus) [IsMarkovKernel K]
    (h : ∀ (n : ℕ) (q : Fin n → PositiveRational),
      (∫ ω in A, positiveProductProbe (X₁ ω) (fun i => ((q i).1 : ℝ)) ∂P) =
        ∫ ω in A, ∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂(K (X₀ ω)) ∂P) :
    (P.restrict A).map X₁ = ((P.restrict A).map X₀).bind K := by
  let κ := K.comap X₀ h₀
  have hcomp : ((P.restrict A).map X₀).bind K = κ ∘ₘ P.restrict A :=
    Measure.bind_map h₀.aemeasurable K.aemeasurable
  rw [hcomp]
  apply positiveMeasure_eq_of_rational_product_integrals
  intro n q
  let H : EPlus →ᵇ ℝ := ∏ i, boundedPositiveRationalProbe (q i)
  have hH (g : EPlus) : H g = positiveProductProbe g (fun i => ((q i).1 : ℝ)) := by
    simp [H, positiveProductProbe, BoundedContinuousFunction.prod_apply]
  simp_rw [← hH]
  rw [integral_map h₁.aemeasurable H.continuous.measurable.aestronglyMeasurable,
    integral_kernel_comp (P.restrict A) κ H.continuous.measurable H.norm_coe_le_norm]
  simp only [hH, κ, Kernel.comap_apply]
  exact h n q

/-- The same event-restricted transition identity for the signed rational probes. -/
theorem signed_terminal_measure_of_probe_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) {X₀ X₁ : Ω → E}
    (h₀ : Measurable X₀) (h₁ : Measurable X₁) (K : Kernel E E) [IsMarkovKernel K]
    (h : ∀ (n : ℕ) (q : Fin n → NonzeroRational),
      (∫ ω in A, signedProductProbe (X₁ ω) (fun i => ((q i).1 : ℝ)) ∂P) =
        ∫ ω in A, ∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂(K (X₀ ω)) ∂P) :
    (P.restrict A).map X₁ = ((P.restrict A).map X₀).bind K := by
  let κ := K.comap X₀ h₀
  have hcomp : ((P.restrict A).map X₀).bind K = κ ∘ₘ P.restrict A :=
    Measure.bind_map h₀.aemeasurable K.aemeasurable
  rw [hcomp]
  apply signedMeasure_eq_of_rational_product_integrals
  intro n q
  let H : E →ᵇ ℂ := ∏ i, boundedSignedRationalProbe (q i)
  have hH (g : E) : H g = signedProductProbe g (fun i => ((q i).1 : ℝ)) := by
    simp [H, signedProductProbe, BoundedContinuousFunction.prod_apply]
  simp_rw [← hH]
  rw [integral_map h₁.aemeasurable H.continuous.measurable.aestronglyMeasurable,
    integral_kernel_comp (P.restrict A) κ H.continuous.measurable H.norm_coe_le_norm]
  simp only [hH, κ, Kernel.comap_apply]
  exact h n q

open GLNSpde.Draft in
/-- After identifying the event-restricted terminal measures, extend from probes to
all bounded Borel observables by conditional-expectation uniqueness on the original filtration. -/
theorem OriginalFiltrationMarkovTerminals.toMarkov {Ω S : Type} [m : MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m} {X : Ω → Path S}
    {K : Time → Time → Kernel S S} (h : OriginalFiltrationMarkovTerminals K P F X)
    (hX : Adapted F (fun t ω => X ω t)) (hK : ∀ r t, r < t → IsMarkovKernel (K r t)) :
    OriginalFiltrationMarkov K P F X := by
  intro r t hrt f hf ⟨C, hC⟩
  let _ : IsMarkovKernel (K r t) := hK r t hrt
  have hm (s : Time) : Measurable (fun ω => X ω s) := (hX s).mono (F.le s) le_rfl
  let κ := (K r t).comap (fun ω => X ω r) (hm r)
  let g (ω : Ω) := ∫ y, f y ∂κ ω
  have hgm : StronglyMeasurable[F r] g :=
    (hf.stronglyMeasurable.integral_kernel (κ := K r t)).comp_measurable (hX r)
  have hfb (x : S) : ‖f x‖ ≤ C := hC x
  have hfi : Integrable (fun ω => f (X ω t)) P :=
    Integrable.of_bound (hf.comp (hm t)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => hfb (X ω t))
  have hgi : Integrable g P :=
    Integrable.of_bound (hgm.mono (F.le r)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by
        simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
          (μ := κ ω) (Filter.Eventually.of_forall hfb))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le r) hfi
    (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_) hgm.aestronglyMeasurable).symm
  have hterm := h r t hrt hA
  rw [Measure.bind_map (hm r).aemeasurable (K r t).aemeasurable] at hterm
  calc
    (∫ ω in A, g ω ∂P) = ∫ y, f y ∂(κ ∘ₘ P.restrict A) :=
      (integral_kernel_comp (P.restrict A) κ hf hfb).symm
    _ = ∫ y, f y ∂((P.restrict A).map (fun ω => X ω t)) := by rw [hterm]; rfl
    _ = ∫ ω in A, f (X ω t) ∂P :=
      integral_map (hm t).aemeasurable hf.aestronglyMeasurable

end LaguerrePolyaEvolutions
