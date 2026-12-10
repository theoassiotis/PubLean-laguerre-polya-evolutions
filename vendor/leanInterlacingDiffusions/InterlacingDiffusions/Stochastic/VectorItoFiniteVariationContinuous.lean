module

public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariation
public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import InterlacingDiffusions.Reflection.StieltjesPrimitive
import Mathlib.Tactic

/-! Common-time actual vector Itô formula with continuous signed Stieltjes drift.
The bundled LaguerreEvolution.Internal.ContinuousVectorItoFormula supplies coordinate integral construction, canonical
terminal identification and continuous-process indistinguishability. Actual
Stieltjes primitive continuity is proved by Reflection.StieltjesPrimitive. 
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
theorem vector_ito_C2_bounded_finiteVariation_continuous {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ)) :
    ∃ I : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
          ∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => vectorPartial f i (X t ω) * K t ω i) T ∧
                I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω) - f (X 0 ω) =
        (∑ i, I i T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, vectorPartial f i (X t ω) ∂(kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, vectorPartial f i (X t ω) ∂(kU i ω).measure))) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i i (X r.toNNReal ω) * K r.toNNReal ω i ^ 2) := by
  classical
  let L : ι → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial f i (X t ω) * K t ω i
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t =>
    ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)).mul (hKa i t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := by
    filter_upwards [hXc, hKc i] with ω hX hK
    exact ((vectorPartial_continuous f hf i).comp hX).mul hK
  have hLb (i) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ ((C₁ * C i : ℝ≥0) : ℝ) := by
    filter_upwards [h₁, hKb i] with ω h₁ω hKω
    intro t
    dsimp only [L]
    rw [norm_mul, NNReal.coe_mul]
    exact mul_le_mul (h₁ω t i) (hKω t) (norm_nonneg _) C₁.coe_nonneg
  have hex (i) := exists_global_bounded_ito_terminal (hB i) ℱ (hBa i) (hind i)
    (L i) (hLa i) (hLc i) (C₁ * C i) (hLb i)
  choose I hIa hIm hIc hI2 hIH using hex
  let S : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i, I i t ω
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hi
    exact continuous_finsetSum _ (fun i _ => hi i)
  let D : ι → ℝ≥0 → Ω → ℝ := fun i T ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i
  let Z : ι → ℝ≥0 → Ω → ℝ := fun i T ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    vectorSecondPartial f i i (X r.toNNReal ω) * K r.toNNReal ω i ^ 2
  let R : ι → ℝ≥0 → Ω → ℝ := fun i T ω =>
    (∫ t in Icc (0 : ℝ≥0) T, vectorPartial f i (X t ω) ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, vectorPartial f i (X t ω) ∂(kU i ω).measure)
  let F : ℝ≥0 → Ω → ℝ := fun T ω => f (X T ω) - f (X 0 ω) -
    (∑ i, D i T ω) - (∑ i, R i T ω) - (1 / 2 : ℝ) * ∑ i, Z i T ω
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := by
    filter_upwards [hXc, ae_all_iff.mpr hKc, ae_all_iff.mpr ha,
      ae_all_iff.mpr hkL, ae_all_iff.mpr hkU] with ω hX hK haω hkLω hkUω
    have hD (i) : Continuous (fun T => D i T ω) :=
      timeIntegralPrimitive_continuous _ (fun s t => (haω i s t).continuousOn_mul
        ((((vectorPartial_continuous f hf i).comp hX).comp continuous_real_toNNReal).continuousOn))
    have hZ (i) : Continuous (fun T => Z i T ω) :=
      continuous_time_integral_of_path
        (fun t ω => vectorSecondPartial f i i (X t ω) * K t ω i ^ 2) ω
          (((vectorSecondPartial_continuous f hf i i).comp hX).mul ((hK i).pow 2))
    have hR (i) : Continuous (fun T => R i T ω) :=
      (Reflection.continuous_stieltjesPrimitive (kL i ω) (hkLω i)
        ((vectorPartial_continuous f hf i).comp hX)).sub
        (Reflection.continuous_stieltjesPrimitive (kU i ω) (hkUω i)
          ((vectorPartial_continuous f hf i).comp hX))
    exact ((((hf.continuous.comp hX).sub continuous_const).sub
      (continuous_finsetSum _ (fun i _ => hD i))).sub
        (continuous_finsetSum _ (fun i _ => hR i))).sub
          (continuous_const.mul (continuous_finsetSum _ (fun i _ => hZ i)))
  have heq (T : ℝ≥0) : S T =ᵐ[P] F T := by
    have hIT (i) := hIH i T
    choose H hH hI using hIT
    obtain ⟨G, hG, hF⟩ := vector_ito_C2_bounded_finiteVariation_fixedTime B hB ℱ hBa hind hcross hjoint
      X a K hXa hXc ha hKa hKc C hKb kL kU hkL hkU hkL0 hkU0 hRa hXI f hf C₁ C₂ h₁ h₂ T
    have hHG (i) : H i = G i := Subtype.ext (Lp.ext ((hH i).trans (hG i).symm))
    filter_upwards [ae_all_iff.mpr hI, hF] with ω hIω hFω
    have hs : (∑ i, I i T ω) =
        ∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (G i) ω := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [hHG i] using hIω i
    change (∑ i, I i T ω) = f (X T ω) - f (X 0 ω) - _ - _ - _
    rw [hs]
    linarith only [hFω]
  have hi := continuous_process_indistinguishable S F hSc hFc heq
  refine ⟨I, fun i => ⟨hIa i, hIm i, hIc i, hI2 i, hIH i⟩, ?_⟩
  filter_upwards [hi] with ω hω
  intro T
  have h := hω T
  change (∑ i, I i T ω) = f (X T ω) - f (X 0 ω) - _ - _ - _ at h
  linarith only [h]

end InterlacingDiffusions.Stochastic
