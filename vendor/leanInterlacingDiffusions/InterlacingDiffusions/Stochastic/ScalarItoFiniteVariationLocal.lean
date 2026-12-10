module

public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationContinuous
public import LaguerreEvolution.Internal.ScalarItoFormula
public import LaguerreEvolution.Internal.C2BoundedCutoff
import Mathlib.Tactic

/-! Actual scalar Itô formula for arbitrary C² tests, continuous adapted diffusion,
and continuous signed Stieltjes finite variation, without deterministic caps.
The bundled LaguerreEvolution.Internal.ScalarItoFormula supplies actual amplitude clipping, C² cutoff jets, and canonical
integral prefix agreement. The localized states retain the same actual regulators;
their Stieltjes terms agree by equality of the derivative weights on each prefix. 
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
theorem scalar_ito_C2_finiteVariation_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω))
    (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hkL0 : ∀ᵐ ω ∂P, kL ω 0 = 0)
    (hkU0 : ∀ᵐ ω ∂P, kU ω 0 = 0)
    (hRa : StronglyAdapted ℱ (fun t ω => kL ω t - kU ω t))
    (hXI : ∀ T, (fun ω => X T ω - X 0 ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) - (kL ω T - kU ω T)) =ᵐ[P]
      continuousLocalIto hB ℱ hBa hind K hKa hKc T)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ J : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ J ∧
      (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∃ G : ℕ → ℝ≥0 → Ω → ℝ,
        (∀ k, StronglyAdapted ℱ (G k) ∧ Martingale (G k) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => G k t ω)) ∧ (∀ t, MemLp (G k t) 2 P) ∧
            ∀ T, ∃ H : predictableL2Closure ℱ P,
              (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                horizonIntegrand (fun t ω => realAmplitudeClip k (deriv f (X t ω) * K t ω)) T ∧
                  G k T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ᵐ ω ∂P, ∀ T (k : ℕ), (∀ s ≤ T, ‖deriv f (X s ω) * K s ω‖ ≤ (k : ℝ)) →
          ∀ t ≤ T, J t ω = G k t ω) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω) - f (X 0 ω) = J T ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω) +
        ((∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kL ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂(kU ω).measure)) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
          iteratedDeriv 2 f (X r.toNNReal ω) * K r.toNNReal ω ^ 2
 := by
  let M := continuousLocalIto hB ℱ hBa hind K hKa hKc
  obtain ⟨hMa, hMc, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  have hM0 : M 0 =ᵐ[P] 0 := continuousLocalIto_zero_time hB ℱ hBa hind K hKa hKc
  let Kn := fun n t ω => realAmplitudeClip n (K t ω)
  have hKna (n) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hKnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hKnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Filter.Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  let Xn := fun n t ω => X t ω - M t ω + I n t ω
  have hXna (n) : StronglyAdapted ℱ (Xn n) := fun t => ((hXa t).sub (hMa t)).add ((hIf n).1 t)
  have hXnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Xn n t ω) := by
    filter_upwards [hXc, hMc, (hIf n).2.2.1] with ω hXω hMω hIω
    exact (hXω.sub hMω).add hIω
  have hI0 (n : ℕ) : I n 0 =ᵐ[P] 0 := by
    obtain ⟨H, hH, hI⟩ := (hIf n).2.2.2.2 0
    exact hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
  have hXnI (n : ℕ) (S : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (Kn n) S ∧
        (fun ω => Xn n S ω - Xn n 0 ω - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) - (kL ω S - kU ω S)) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H, hH, hI⟩ := (hIf n).2.2.2.2 S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hXI S, hM0, hI0 n, hI] with ω hXω hMω hIω hISω
    change X S ω - X 0 ω - _ - (kL ω S - kU ω S) = M S ω at hXω
    change M 0 ω = 0 at hMω
    change I n 0 ω = 0 at hIω
    dsimp only [Xn]
    linarith only [hXω, hMω, hIω, hISω]
  have hcut (m : ℕ) := exists_C2_bounded_cutoff f hf (m : ℝ≥0)
  choose g hgc hgs hgb hjets using hcut
  choose C₁ C₂ hb₁ hb₂ using hgb
  have hbounded (n m : ℕ) := scalar_ito_C2_bounded_finiteVariation_continuous hB ℱ hBa hind (Xn n) a (Kn n)
    (hXna n) (hXnc n) ha (hKna n) (hKnc n) n (hKnb n) kL kU hkL hkU hkL0 hkU0 hRa (hXnI n) (g m) (hgc m) (C₁ m) (C₂ m)
    (Filter.Eventually.of_forall fun ω t => hb₁ m (Xn n t ω))
    (Filter.Eventually.of_forall fun ω t => hb₂ m (Xn n t ω))
  choose N hNa hNm hNc hN2 hNH hF using hbounded
  have hfd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  let W := fun t ω => deriv f (X t ω) * K t ω
  have hWa : StronglyAdapted ℱ W := fun t => (hfd.comp_stronglyMeasurable (hXa t)).mul (hKa t)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hXc, hKc] with ω hXω hKω
    exact (hfd.comp hXω).mul hKω
  let J := continuousLocalIto hB ℱ hBa hind W hWa hWc
  obtain ⟨hJa, hJc, G, hGf, hJchar⟩ := continuousLocalIto_spec hB ℱ hBa hind W hWa hWc
  let L := fun n m t ω => deriv (g m) (Xn n t ω) * Kn n t ω
  have hgd (m) : Continuous (deriv (g m)) := by
    simpa only [iteratedDeriv_one] using (hgc m).continuous_iteratedDeriv 1 (by norm_num)
  have hLa (n m) : StronglyAdapted ℱ (L n m) := fun t =>
    ((hgd m).comp_stronglyMeasurable (hXna n t)).mul (hKna n t)
  have hLc (n m) : ∀ᵐ ω ∂P, Continuous (fun t => L n m t ω) := by
    filter_upwards [hXnc n, hKnc n] with ω hXω hKω
    exact ((hgd m).comp hXω).mul hKω
  have hLb (n m : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖L n m t ω‖ ≤ ((C₁ m * (n : ℝ≥0) : ℝ≥0) : ℝ) := by
    filter_upwards [hKnb n] with ω hKω
    intro t
    simpa only [L, norm_mul, NNReal.coe_mul] using
      mul_le_mul (hb₁ m (Xn n t ω)) (hKω t) (norm_nonneg _) (C₁ m).coe_nonneg
  have hJN (n m : ℕ) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind W hWa hWc
    (L n m) (hLa n m) (hLc n m) (C₁ m * (n : ℝ≥0)) (hLb n m) (N n m) (hNc n m) (hNH n m)
  have hFall := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun m : ℕ => hF n m))
  have hJNall := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun m : ℕ => hJN n m))
  refine ⟨J, hJa, hJc, ⟨G, hGf, hJchar⟩, ?_⟩
  filter_upwards [hXc, hKc, hchar, hFall, hJNall] with ω hXω hKω hcharω hFω hJNω
  intro T
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hKω.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hXω.continuousOn
  let n : ℕ := ⌈C⌉₊
  let m : ℕ := ⌈D⌉₊
  have hKb (s : ℝ≥0) (hs : s ≤ T) : ‖K s ω‖ ≤ (n : ℝ) := (hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C)
  have hXb (s : ℝ≥0) (hs : s ≤ T) : ‖X s ω‖ ≤ ((m : ℝ≥0) : ℝ) :=
    (hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)
  have hXe (s : ℝ≥0) (hs : s ≤ T) : Xn n s ω = X s ω := by
    dsimp only [Xn, M]
    rw [hcharω T n hKb s hs]
    ring
  have hKe (s : ℝ≥0) (hs : s ≤ T) : Kn n s ω = K s ω := realAmplitudeClip_eq_of_bound n _ (hKb s hs)
  have hweights : ∀ s ≤ T, W s ω = L n m s ω := by
    intro s hs
    dsimp only [W, L]
    rw [hXe s hs, hKe s hs, (hjets m (X s ω) (hXb s hs)).2.1]
  have hJe : J T ω = N n m T ω := hJNω n m T hweights T le_rfl
  have hDrift : (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv (g m) (Xn n r.toNNReal ω) * a r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hXe _ hs, (hjets m (X r.toNNReal ω) (hXb _ hs)).2.1]
  have hQuad : (∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 (g m) (Xn n r.toNNReal ω) * Kn n r.toNNReal ω ^ 2) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (X r.toNNReal ω) * K r.toNNReal ω ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hXe _ hs, hKe _ hs, (hjets m (X r.toNNReal ω) (hXb _ hs)).2.2]
  have hStieltjes (k : StieltjesFunction ℝ≥0) :
      (∫ t in Icc (0 : ℝ≥0) T, deriv (g m) (Xn n t ω) ∂k.measure) =
        ∫ t in Icc (0 : ℝ≥0) T, deriv f (X t ω) ∂k.measure := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only
    rw [hXe s hs.2, (hjets m (X s ω) (hXb s hs.2)).2.1]
  have h := hFω n m T
  rw [hXe T le_rfl, hXe 0 (bot_le), (hjets m (X T ω) (hXb T le_rfl)).1,
    (hjets m (X 0 ω) (hXb 0 (bot_le))).1, hDrift, hStieltjes (kL ω), hStieltjes (kU ω), hQuad, ← hJe] at h
  exact h


end InterlacingDiffusions.Stochastic
