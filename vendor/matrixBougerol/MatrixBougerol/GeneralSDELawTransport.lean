module

public import MatrixBougerol.PicardLawTransport
public import MatrixBougerol.GeneralSDELawRealization
public import MatrixBougerol.GeneralLocalSDEUniqueness

/-! Cross-model joint laws of actual globally Lipschitz finite-driver SDE
solutions with deterministic initial state. Actual source Picard iterates and
their solution limits are constructed internally. Supplied solutions need
only be continuous and adapted: no state moments or convergence are assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.PicardLawTransport
open MatrixBougerol.GeneralSDELawRealization MatrixBougerol.GeneralLocalSDEUniqueness

namespace MatrixBougerol.GeneralSDELawTransport

/-- Globally Lipschitz canonical SDE solutions with the same deterministic
initial state have the same joint law with their entire Brownian drivers,
on different probability spaces and in arbitrary qualifying filtrations. -/
theorem globally_lipschitz_solution_joint_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hBi : iIndepFun (fun a ω t => B a t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (C : Fin m → ℝ≥0 → Ω' → ℝ) (hC : ∀ a, IsBrownianReal (C a) Q)
    (𝒢 : Filtration ℝ≥0 mΩ') (hCa : ∀ a, StronglyAdapted 𝒢 (C a))
    (hinc : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C a t ω - C a s ω) inferInstance) (𝒢 s) Q)
    (hCi : iIndepFun (fun a ω t => C a t ω) Q)
    (hcrossC : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => C i t ω - C i s ω) (fun ω => C j t ω - C j s ω) Q)
    (hjointC : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (C i t ω - C i s ω, C j t ω - C j s ω)) inferInstance) (𝒢 s) Q)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσL : ∀ i a, LipschitzWith Lσ (fun z => σ z i a))
    (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ) * (1 + ‖z‖))
    (hσ : ∀ z i a, ‖σ z i a‖ ≤ (Cσ : ℝ) * (1 + ‖z‖))
    (x₀ : Fin n → ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω' → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted 𝒢 Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
        (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσL i a).continuous.comp hc) T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[Q] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hC a) 𝒢 (hCa a) (hinc a) (fun t ω => σ (Y t ω) i a)
        (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (hσL i a).continuous.comp hc) T ω) :
    IdentDistrib
      (fun ω => ((fun t => X t ω), (fun p : Fin m × ℝ≥0 => B p.1 p.2 ω)))
      (fun ω => ((fun t => Y t ω), (fun p : Fin m × ℝ≥0 => C p.1 p.2 ω))) P Q := by
  obtain ⟨Xk, hXka, hXkc, hXk0, hXkr, hXLa, hXLc, hXL0, hXLr⟩ :=
    exists_general_sde_picard_realization n m B hB ℱ hBa hind
      b σ Lb Lσ Cb Cσ hbL hσL hb hσ x₀
  obtain ⟨Yk, hYka, hYkc, hYk0, hYkr, hYLa, hYLc, hYL0, hYLr⟩ :=
    exists_general_sde_picard_realization n m C hC 𝒢 hCa hinc
      b σ Lb Lσ Cb Cσ hbL hσL hb hσ x₀
  let XL := vectorPicardGlobalLimit Xk
  let YL := vectorPicardGlobalLimit Yk
  have hXLeq (i T) : (fun ω => XL T ω i) =ᵐ[P] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (XL r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (XL t ω) i a)
        (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hXLa t))
        (hXLc.mono fun _ hc => (hσL i a).continuous.comp hc) T ω := by
    filter_upwards [hXLr, hXL0] with ω hr hz
    have h0 : XL 0 ω i = x₀ i := congrFun hz i
    have h := hr T i
    change XL T ω i - XL 0 ω i - _ = _ at h
    linarith only [h, h0]
  have hYLeq (i T) : (fun ω => YL T ω i) =ᵐ[Q] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (YL r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hC a) 𝒢 (hCa a) (hinc a) (fun t ω => σ (YL t ω) i a)
        (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hYLa t))
        (hYLc.mono fun _ hc => (hσL i a).continuous.comp hc) T ω := by
    filter_upwards [hYLr, hYL0] with ω hr hz
    have h0 : YL 0 ω i = x₀ i := congrFun hz i
    have h := hr T i
    change YL T ω i - YL 0 ω i - _ = _ at h
    linarith only [h, h0]
  have hx := globally_lipschitz_pathwise_unique n m B hB ℱ hBa hind hcross hjoint
    b σ Lb Lσ hbL hσL (fun _ => x₀) X XL hXa hXLa hXc hXLc hXeq hXLeq
  have hy := globally_lipschitz_pathwise_unique n m C hC 𝒢 hCa hinc hcrossC hjointC
    b σ Lb Lσ hbL hσL (fun _ => x₀) Y YL hYa hYLa hYc hYLc hYeq hYLeq
  have hlaw := canonical_picard_limits_joint_identDistrib hB ℱ hBa hind hBi
    hC 𝒢 hCa hinc hCi b σ (fun i => (hbL i).continuous)
    (fun i a => (hσL i a).continuous) x₀ Xk Yk hXk0 hYk0 hXka hYka hXkc hYkc hXkr hYkr
  have hxe : (fun ω => ((fun t => XL t ω), (fun p : Fin m × ℝ≥0 => B p.1 p.2 ω))) =ᵐ[P]
      (fun ω => ((fun t => X t ω), (fun p : Fin m × ℝ≥0 => B p.1 p.2 ω))) := by
    filter_upwards [hx] with ω h
    exact Prod.ext (funext fun t => (h t).symm) rfl
  have hye : (fun ω => ((fun t => YL t ω), (fun p : Fin m × ℝ≥0 => C p.1 p.2 ω))) =ᵐ[Q]
      (fun ω => ((fun t => Y t ω), (fun p : Fin m × ℝ≥0 => C p.1 p.2 ω))) := by
    filter_upwards [hy] with ω h
    exact Prod.ext (funext fun t => (h t).symm) rfl
  exact (IdentDistrib.of_ae_eq hlaw.aemeasurable_fst hxe).symm.trans
    (hlaw.trans (IdentDistrib.of_ae_eq hlaw.aemeasurable_snd hye))

end MatrixBougerol.GeneralSDELawTransport
