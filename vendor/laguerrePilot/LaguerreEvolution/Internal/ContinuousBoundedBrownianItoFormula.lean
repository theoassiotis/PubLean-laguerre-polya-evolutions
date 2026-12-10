module

public import LaguerreEvolution.Internal.BoundedBrownianItoFormula
public import LaguerreEvolution.Internal.LocallyBoundedItoIntegral
import Mathlib.Tactic

/-! A common-time bounded C² Brownian Itô identity for an actual continuous integral version. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma continuous_time_integral_of_path {Ω : Type*} (K : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => K t ω)) :
    Continuous (fun T : ℝ≥0 => ∫ s in Ioc (0 : ℝ) (T : ℝ), K s.toNNReal ω) := by
  let F : ℝ → ℝ := fun s => K s.toNNReal ω
  have hF : Continuous F := hc.comp continuous_real_toNNReal
  have hI : Continuous (fun T : ℝ => ∫ s in (0 : ℝ)..T, F s) :=
    intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable a b) 0
  have heq : (fun T : ℝ≥0 => ∫ s in Ioc (0 : ℝ) (T : ℝ), K s.toNNReal ω) =
      fun T : ℝ≥0 => ∫ s in (0 : ℝ)..(T : ℝ), F s := by
    funext T
    exact (intervalIntegral.integral_of_le T.coe_nonneg).symm
  rw [heq]
  exact hI.comp NNReal.continuous_coe

lemma exists_global_bounded_ito_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        ∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
            I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  let hb' : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (C : ℝ) :=
    fun _ => hb.mono fun _ h t _ => h t
  obtain ⟨I, hIa, hIm, hIc, hI2, _, hI⟩ :=
    exists_global_locally_bounded_ito hB ℱ hBa hind K ha hp (fun _ => C) hb'
  refine ⟨I, hIa, hIm, hIc, hI2, ?_⟩
  intro T
  let hbT : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖K t ω‖ ≤ (C : ℝ) := hb.mono fun _ h t _ => h t
  let H := horizonAdaptedInput ℱ K ha hp C T hbT
  refine ⟨H, horizonAdaptedInput_coeFn ℱ K ha hp C T hbT, ?_⟩
  have h := hI ⌈T⌉₊ T (Nat.le_ceil T)
  change I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
    (predictableL2Truncate ℱ P T (horizonAdaptedInput ℱ K ha hp C (⌈T⌉₊ : ℝ≥0) (hb' ⌈T⌉₊))) at h
  rw [horizonAdaptedInput_truncate ℱ K ha hp C C T (⌈T⌉₊ : ℝ≥0) (Nat.le_ceil T) hbT (hb' ⌈T⌉₊)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma brownian_ito_C2_bounded_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ x, ‖deriv f x‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (C₂ : ℝ)) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => deriv f (B t ω)) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ᵐ ω ∂P, ∀ T, f (B T ω) - f (B 0 ω) = I T ω +
          (1 / 2 : ℝ) * ∫ s in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (B s.toNNReal ω) := by
  let K : ℝ≥0 → Ω → ℝ := fun t ω => deriv f (B t ω)
  have hg : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have ha : StronglyAdapted ℱ K := fun t => hg.comp_stronglyMeasurable (hBa t)
  have hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := hB.cont.mono fun _ h => hg.comp h
  have hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C₁ : ℝ) := .of_forall fun ω t => h₁ (B t ω)
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind K ha hp C₁ hb
  let J : ℝ≥0 → Ω → ℝ := fun T ω => f (B T ω) - f (B 0 ω) -
    (1 / 2 : ℝ) * ∫ s in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (B s.toNNReal ω)
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [hB.cont] with ω hc
    have hc₂ : Continuous (fun t => iteratedDeriv 2 f (B t ω)) :=
      (hf.continuous_iteratedDeriv' 2).comp hc
    exact ((hf.continuous.comp hc).sub continuous_const).sub
      (continuous_const.mul (continuous_time_integral_of_path (fun t ω => iteratedDeriv 2 f (B t ω)) ω hc₂))
  have heq (T) : I T =ᵐ[P] J T := by
    obtain ⟨H, hH, hI⟩ := hIH T
    obtain ⟨G, hG, hF⟩ := brownian_ito_C2_bounded_fixedTime hB ℱ hBa hind f hf C₁ C₂ h₁ h₂ T
    have hHG : H = G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    rw [← hHG] at hF
    filter_upwards [hI, hF] with ω hIω hFω
    change I T ω = f (B T ω) - f (B 0 ω) - _
    linarith only [hIω, hFω]
  have hindist := continuous_process_indistinguishable I J hIc hJc heq
  refine ⟨I, hIa, hIm, hIc, hI2, hIH, ?_⟩
  filter_upwards [hindist] with ω hω
  intro T
  have h := hω T
  change I T ω = f (B T ω) - f (B 0 ω) - _ at h
  linarith only [h]

end LaguerreGeneral.Internal
