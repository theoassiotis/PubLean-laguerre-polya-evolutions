module

public import MatrixBougerol.ScalarAbsorbingZero
public import MatrixBougerol.FiniteDriverDifferenceEnergy

/-! Pathwise uniqueness of globally Lipschitz finite-driver canonical SDEs
among all continuous adapted solutions. No moment or amplitude bound occurs. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.ScalarAbsorbingZero
open MatrixBougerol.FiniteDriverDifferenceEnergy

namespace MatrixBougerol.GeneralLocalSDEUniqueness

/-- Actual globally Lipschitz canonical SDEs with the same initial state are
indistinguishable. Initial/state moments, deterministic amplitude bounds and
expected-energy inequalities are not hypotheses. -/
theorem globally_lipschitz_pathwise_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσ : ∀ i j, LipschitzWith Lσ (fun z => σ z i j))
    (ξ : Ω → Fin n → ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (fun t ω => σ (X t ω) i j)
        (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i j).continuous.comp hc) T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) +
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (fun t ω => σ (Y t ω) i j)
        (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (hσ i j).continuous.comp hc) T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let Z := fun i t ω => X t ω i - Y t ω i
  let a := fun i t ω => b (X t ω) i - b (Y t ω) i
  let H := fun i j t ω => σ (X t ω) i j - σ (Y t ω) i j
  have hZa i : StronglyAdapted ℱ (Z i) := fun t =>
    ((continuous_apply i).comp_stronglyMeasurable (hXa t)).sub
      ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hZc i : ∀ᵐ ω ∂P, Continuous (fun t => Z i t ω) :=
    (hXc.and hYc).mono fun _ h => ((continuous_apply i).comp h.1).sub ((continuous_apply i).comp h.2)
  have hac i : ∀ᵐ ω ∂P, Continuous (fun t => a i t ω) :=
    (hXc.and hYc).mono fun _ h => ((hb i).continuous.comp h.1).sub ((hb i).continuous.comp h.2)
  have hHa i j : StronglyAdapted ℱ (H i j) := fun t =>
    ((hσ i j).continuous.comp_stronglyMeasurable (hXa t)).sub
      ((hσ i j).continuous.comp_stronglyMeasurable (hYa t))
  have hHc i j : ∀ᵐ ω ∂P, Continuous (fun t => H i j t ω) :=
    (hXc.and hYc).mono fun _ h => ((hσ i j).continuous.comp h.1).sub ((hσ i j).continuous.comp h.2)
  obtain ⟨hZ0, hZI⟩ := difference_residual B hB ℱ hBa hind b σ Lb Lσ hb hσ
    ξ X Y hXa hYa hXc hYc hXeq hYeq
  have hRI := energy_sde B hB ℱ hBa hind hcross hjoint Z a H hZa hZc hac hHa hHc hZI
  let C : ℝ≥0 := (n : ℝ≥0) * (1 + Lb ^ 2) + (n : ℝ≥0) * (m : ℝ≥0) * Lσ ^ 2
  let D : Fin m → ℝ≥0 := fun _ => (n : ℝ≥0) * (1 + Lσ ^ 2)
  have hAb : ∀ᵐ ω ∂P, ∀ t, |energyDrift Z a H t ω| ≤ (C : ℝ) * energy Z t ω := by
    apply Eventually.of_forall
    intro ω t
    simpa only [C, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_pow,
      NNReal.coe_natCast] using lipschitz_drift_energy_bound b σ Lb Lσ hb hσ X Y t ω
  have hKb j : ∀ᵐ ω ∂P, ∀ t, |energyDiffusion Z H j t ω| ≤ (D j : ℝ) * energy Z t ω := by
    apply Eventually.of_forall
    intro ω t
    simpa only [D, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_pow,
      NNReal.coe_natCast] using lipschitz_diffusion_energy_bound σ Lσ hσ X Y j t ω
  have hz := scalar_absorbing_zero m B hB ℱ hBa hind hcross hjoint
    (energy Z) (energyDrift Z a H) (energy_adapted ℱ Z hZa) (energy_continuous Z hZc)
    (energyDrift_continuous Z a H hZc hac hHc) (energyDiffusion Z H)
    (energyDiffusion_adapted ℱ Z H hZa hHa) (energyDiffusion_continuous Z H hZc hHc)
    (energy_zero Z hZ0) (Eventually.of_forall fun ω t => energy_nonneg Z t ω)
    C D hAb hKb (fun T => hRI.mono fun _ h => h T)
  filter_upwards [hz] with ω hω
  intro t
  funext i
  have hle : (Z i t ω) ^ 2 ≤ energy Z t ω :=
    Finset.single_le_sum (fun j _ => sq_nonneg (Z j t ω)) (Finset.mem_univ i)
  have he : (Z i t ω) ^ 2 = 0 := le_antisymm (hle.trans_eq (hω t)) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

end MatrixBougerol.GeneralLocalSDEUniqueness
