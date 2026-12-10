module

public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariation
public import LaguerreEvolution.Internal.ContinuousScalarItoFormula
public import InterlacingDiffusions.Reflection.StieltjesPrimitive
import Mathlib.Tactic

/-! One common-time scalar Itô formula with continuous signed Stieltjes drift.
The bundled LaguerreEvolution.Internal.ContinuousScalarItoFormula supplies actual integral construction, canonical terminal
identification, and dense-time continuous-process upgrade. The new Stieltjes
primitive continuity is proved for the actual lower/upper regulator measures. 
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
theorem scalar_ito_C2_bounded_finiteVariation_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω))
    (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hkL0 : ∀ᵐ ω ∂P, kL ω 0 = 0)
    (hkU0 : ∀ᵐ ω ∂P, kU ω 0 = 0)
    (hRa : StronglyAdapted ℱ (fun t ω => kL ω t - kU ω t))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) - (kL ω S - kU ω S)) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t, ‖deriv f (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t, ‖iteratedDeriv 2 f (X t ω)‖ ≤ (C₂ : ℝ)) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => deriv f (X t ω) * K t ω) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ᵐ ω ∂P, ∀ T, f (X T ω) - f (X 0 ω) = I T ω +
          (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω) +
          ((∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kL ω).measure) -
            (∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kU ω).measure)) +
          (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
            iteratedDeriv 2 f (X r.toNNReal ω) * K r.toNNReal ω ^ 2
 := by
  have hg₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hg₂ : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  let L := fun t ω => deriv f (X t ω) * K t ω
  have hLa : StronglyAdapted ℱ L := fun t =>
    (hg₁.comp_stronglyMeasurable (hXa t)).mul (hKa t)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := by
    filter_upwards [hXc, hKc] with ω hX hK
    exact (hg₁.comp hX).mul hK
  have hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ ((C₁ * C : ℝ≥0) : ℝ) := by
    filter_upwards [h₁, hKb] with ω h₁ω hKω
    intro t
    simpa only [L, norm_mul, NNReal.coe_mul] using
      mul_le_mul (h₁ω t) (hKω t) (norm_nonneg _) C₁.coe_nonneg
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH⟩ := exists_global_bounded_ito_terminal
    hB ℱ hBa hind L hLa hLc (C₁ * C) hLb
  let J := fun T ω => f (X T ω) - f (X 0 ω) -
    (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω) -
    ((∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kL ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kU ω).measure)) -
    (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (X r.toNNReal ω) * K r.toNNReal ω ^ 2
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [hXc, hKc, ha, hkL, hkU] with ω hX hK haω hkLω hkUω
    have hD : Continuous (fun T : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        deriv f (X r.toNNReal ω) * a r.toNNReal ω) :=
      timeIntegralPrimitive_continuous _ (fun s t => (haω s t).continuousOn_mul
        (((hg₁.comp hX).comp continuous_real_toNNReal).continuousOn))
    have hQ := continuous_time_integral_of_path
      (fun t ω => iteratedDeriv 2 f (X t ω) * K t ω ^ 2) ω ((hg₂.comp hX).mul (hK.pow 2))
    have hR : Continuous (fun T : ℝ≥0 =>
        (∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kL ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kU ω).measure)) :=
      (Reflection.continuous_stieltjesPrimitive (kL ω) hkLω (hg₁.comp hX)).sub
        (Reflection.continuous_stieltjesPrimitive (kU ω) hkUω (hg₁.comp hX))
    exact ((((hf.continuous.comp hX).sub continuous_const).sub hD).sub hR).sub
      (continuous_const.mul hQ)
  have heq (T) : I T =ᵐ[P] J T := by
    obtain ⟨H, hH, hI⟩ := hIH T
    obtain ⟨G, hG, hF⟩ := scalar_ito_C2_bounded_finiteVariation_fixedTime hB ℱ hBa hind X a K hXa hXc ha
      hKa hKc C hKb kL kU hkL hkU hkL0 hkU0 hRa hXI f hf C₁ C₂ h₁ h₂ T
    have hHG : H = G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    rw [← hHG] at hF
    filter_upwards [hI, hF] with ω hIω hFω
    change I T ω = f (X T ω) - f (X 0 ω) - _ - _ - _
    linarith only [hIω, hFω]
  have hindist := continuous_process_indistinguishable I J hIc hJc heq
  refine ⟨I, hIa, hIm, hIc, hI2, hIH, ?_⟩
  filter_upwards [hindist] with ω hω
  intro T
  have h := hω T
  change I T ω = f (X T ω) - f (X 0 ω) - _ - _ - _ at h
  linarith only [h]


end InterlacingDiffusions.Stochastic
