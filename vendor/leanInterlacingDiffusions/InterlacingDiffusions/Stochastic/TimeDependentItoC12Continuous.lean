module
public import InterlacingDiffusions.Stochastic.TimeDependentItoC12Fixed
public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariationContinuous
import Mathlib.Tactic

/-! Common-time formula from the bounded C¹,² fixed-time formula, continuity
of the actual Lebesgue/Stieltjes primitives, and the checked original-filtration
continuous bounded integrals. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
namespace InterlacingDiffusions.Stochastic

theorem timeDependent_ito_C12_bounded_finiteVariation_continuous {Ω ι : Type*}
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
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (F : ℝ → (ι → ℝ) → ℝ) (J : C12Jets F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖c12LinearWeight J X i t ω‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖c12QuadraticWeight J X i j t ω‖ ≤ (C₂ : ℝ)) :
    ∃ I : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
          ∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => c12LinearWeight J X i t ω * K t ω i) T ∧
                I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, F T (X T ω) - F 0 (X 0 ω) =
        (∑ i, I i T ω) +
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          c12TimeWeight J X r.toNNReal ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), c12LinearWeight J X i r.toNNReal ω * a r.toNNReal ω i) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kU i ω).measure))) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          c12QuadraticWeight J X i i r.toNNReal ω * K r.toNNReal ω i ^ 2)
 := by
  classical
  let V := timeSpacePair X
  have hVa : StronglyAdapted ℱ V := timeSpacePair_stronglyAdapted ℱ X hXa
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    hXc.mono fun ω h => timeSpacePair_continuous X ω h
  let L : ι → ℝ≥0 → Ω → ℝ := fun i t ω => c12LinearWeight J X i t ω * K t ω i
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t =>
    ((J.continuous_partial i).comp_stronglyMeasurable (hVa t)).mul (hKa i t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := by
    filter_upwards [hVc, hKc i] with ω hX hK
    exact ((J.continuous_partial i).comp hX).mul hK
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
    c12LinearWeight J X i r.toNNReal ω * a r.toNNReal ω i
  let Z : ι → ℝ≥0 → Ω → ℝ := fun i T ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    c12QuadraticWeight J X i i r.toNNReal ω * K r.toNNReal ω i ^ 2
  let R : ι → ℝ≥0 → Ω → ℝ := fun i T ω =>
    (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kU i ω).measure)
  let DT : ℝ≥0 → Ω → ℝ := fun T ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    c12TimeWeight J X r.toNNReal ω
  let Y : ℝ≥0 → Ω → ℝ := fun T ω => F T (X T ω) - F 0 (X 0 ω) - DT T ω -
    (∑ i, D i T ω) - (∑ i, R i T ω) - (1 / 2 : ℝ) * ∑ i, Z i T ω
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [hVc, ae_all_iff.mpr hKc, ae_all_iff.mpr ha,
      ae_all_iff.mpr hkL, ae_all_iff.mpr hkU] with ω hX hK haω hkLω hkUω
    have hTime : Continuous (fun T => DT T ω) :=
      continuous_time_integral_of_path
        (fun t ω => c12TimeWeight J X t ω) ω
        (J.continuous_time.comp hX)
    have hD (i) : Continuous (fun T => D i T ω) :=
      timeIntegralPrimitive_continuous _ (fun s t => (haω i s t).continuousOn_mul
        ((((J.continuous_partial i).comp hX).comp continuous_real_toNNReal).continuousOn))
    have hZ (i) : Continuous (fun T => Z i T ω) :=
      continuous_time_integral_of_path
        (fun t ω => c12QuadraticWeight J X i i t ω * K t ω i ^ 2) ω
          (((J.continuous_secondPartial i i).comp hX).mul ((hK i).pow 2))
    have hR (i) : Continuous (fun T => R i T ω) :=
      (Reflection.continuous_stieltjesPrimitive (kL i ω) (hkLω i)
        ((J.continuous_partial i).comp hX)).sub
        (Reflection.continuous_stieltjesPrimitive (kU i ω) (hkUω i)
          ((J.continuous_partial i).comp hX))
    exact (((((J.continuous_value.comp hX).sub continuous_const).sub hTime).sub
      (continuous_finsetSum _ (fun i _ => hD i))).sub
        (continuous_finsetSum _ (fun i _ => hR i))).sub
          (continuous_const.mul (continuous_finsetSum _ (fun i _ => hZ i)))
  have heq (T : ℝ≥0) : S T =ᵐ[P] Y T := by
    have hIT (i) := hIH i T
    choose H hH hI using hIT
    obtain ⟨G, hG, hF⟩ := timeDependent_ito_C12_bounded_finiteVariation_fixedTime B hB ℱ hBa hind hcross hjoint
      X a K hXa hXc ha hKa hKc C hKb kL kU hkL hkU hXI F J C₁ C₂ h₁ h₂ T
    have hHG (i) : H i = G i := Subtype.ext (Lp.ext ((hH i).trans (hG i).symm))
    filter_upwards [ae_all_iff.mpr hI, hF] with ω hIω hFω
    have hs : (∑ i, I i T ω) =
        ∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (G i) ω := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [hHG i] using hIω i
    change (∑ i, I i T ω) = F T (X T ω) - F 0 (X 0 ω) - _ - _ - _ - _
    rw [hs]
    simp only [spatialVariationIntegral, spatialQuadraticIntegral, c12TimeIntegral, Finset.sum_add_distrib] at hFω
    linarith only [hFω]
  have hi := continuous_process_indistinguishable S Y hSc hFc heq
  refine ⟨I, fun i => ⟨hIa i, hIm i, hIc i, hI2 i, hIH i⟩, ?_⟩
  filter_upwards [hi] with ω hω
  intro T
  have h := hω T
  change (∑ i, I i T ω) = F T (X T ω) - F 0 (X 0 ω) - _ - _ - _ - _ at h
  linarith only [h]


end InterlacingDiffusions.Stochastic
