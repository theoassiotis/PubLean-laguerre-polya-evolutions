module

public import MatrixBougerol.MultiplicativeRowEnergyAlgebra
public import MatrixBougerol.FiniteDriverDifferenceEnergy
public import MatrixBougerol.MatrixMultiplicativeUniqueness

/-! Actual row-energy dynamics for the right multiplicative source SDE.
The coefficient contractions are proved polynomial identities, and the
energy equation is obtained from genuine finite-driver Itô calculus. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixMultiplicativeUniqueness
open MatrixBougerol.FiniteDriverDifferenceEnergy MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousMatrixItoProduct

namespace MatrixBougerol.MultiplicativeRowEnergy

/-- Every actual row of the multiplicative equation with drift `-ν M`
has scalar energy drift `(N-2ν)R`, with the literal canonical noise
coefficients. No state moments, amplitude bound or bracket is assumed. -/
theorem multiplicative_row_energy_sde
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (i : n) :
    ∃ hqa : ∀ a, StronglyAdapted ℱ (fun t ω => rowEnergyNoise a (rowCoordinates (M t ω) i)),
    ∃ hqc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => rowEnergyNoise a (rowCoordinates (M t ω) i)),
    ∀ᵐ ω ∂P, ∀ T, rowEnergy (M T ω) i - rowEnergy (M 0 ω) i -
      (∫ u in Ioc (0 : ℝ) (T : ℝ),
        ((Fintype.card n : ℝ) - 2*ν) * rowEnergy (M u.toNNReal ω) i) =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => rowEnergyNoise a (rowCoordinates (M t ω) i)) (hqa a) (hqc a) T ω := by
  classical
  let e : (n × Bool) ≃ Fin (Fintype.card (n × Bool)) := Fintype.equivFin _
  let f : (n × n × Bool) ≃ Fin (Fintype.card (n × n × Bool)) := Fintype.equivFin _
  let Z := fun k t ω => rowCoordinates (M t ω) i (e.symm k)
  let A := fun k t ω => -ν * Z k t ω
  let H := fun k a t ω => rowDiffusion (f.symm a) (rowCoordinates (M t ω) i) (e.symm k)
  have hZa k : StronglyAdapted ℱ (Z k) := fun t =>
    ((continuous_apply (e.symm k)).comp (continuous_rowCoordinates i)).comp_stronglyMeasurable (hMa t)
  have hZc k : ∀ᵐ ω ∂P, Continuous (fun t => Z k t ω) := hMc.mono fun _ hc =>
    ((continuous_apply (e.symm k)).comp (continuous_rowCoordinates i)).comp hc
  have hAc k : ∀ᵐ ω ∂P, Continuous (fun t => A k t ω) :=
    (hZc k).mono fun _ hc => continuous_const.mul hc
  have hHa k a : StronglyAdapted ℱ (H k a) := fun t =>
    ((continuous_rowDiffusion (f.symm a) (e.symm k)).comp (continuous_rowCoordinates i)).comp_stronglyMeasurable (hMa t)
  have hHc k a : ∀ᵐ ω ∂P, Continuous (fun t => H k a t ω) := hMc.mono fun _ hc =>
    ((continuous_rowDiffusion (f.symm a) (e.symm k)).comp (continuous_rowCoordinates i)).comp hc
  have hZI k T : (fun ω => Z k T ω - Z k 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), A k u.toNNReal ω) =ᵐ[P] fun ω => ∑ a,
      continuousLocalIto (hB (f.symm a)) ℱ (hBa (f.symm a)) (hind (f.symm a))
        (H k a) (hHa k a) (hHc k a) T ω := by
    let c := e.symm k
    have he := hMI c.2 i c.1 T
    rw [forwardIntegral_coordinates B hB ℱ hBa hind M hMa hMc c.2 i c.1] at he
    have hs ω : (∑ a, continuousLocalIto (hB (f.symm a)) ℱ (hBa (f.symm a)) (hind (f.symm a))
        (H k a) (hHa k a) (hHc k a) T ω) =
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => diffusionCoordinates a (coordinatesOfMatrix (M t ω)) (i,c.1,c.2))
          (fun t => (lipschitzWith_diffusionCoordinate a (i,c.1,c.2)).continuous.comp_stronglyMeasurable
            (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)))
          (hMc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a (i,c.1,c.2)).continuous.comp
            (continuous_coordinatesOfMatrix.comp hc)) T ω := by
      rw [← f.symm.sum_comp]
      apply Finset.sum_congr rfl
      intro a ha
      have hh : H k a = fun t ω => diffusionCoordinates (f.symm a)
          (coordinatesOfMatrix (M t ω)) (i,c.1,c.2) := by rfl
      exact congrFun (congrFun (continuousLocalIto_eq_of_integrand_eq (hB (f.symm a)) ℱ
        (hBa (f.symm a)) (hind (f.symm a)) _ _ (hHa k a) _ (hHc k a) _ hh) T) ω
    have hd ω : (fun u : ℝ => A k u.toNNReal ω) = fun u =>
        matrixEntryCoordinate (fun t ω => (-ν) • M t ω) c.2 i c.1 u.toNNReal ω := by
      funext u
      change -ν * rowCoordinates (M u.toNNReal ω) i c = _
      rcases c with ⟨j,b⟩
      cases b <;> simp [rowCoordinates, matrixEntryCoordinate,
        ComplexItoProduct.complexCoordinate, Complex.real_smul]
    filter_upwards [he] with ω hω
    rw [hs ω, hd ω]
    exact hω
  have hE := energy_sde (fun a => B (f.symm a)) (fun a => hB (f.symm a)) ℱ
    (fun a => hBa (f.symm a)) (fun a => hind (f.symm a))
    (fun a b hab s t hst => hcross (f.symm a) (f.symm b) (fun h => hab (f.symm.injective h)) s t hst)
    (fun a b hab s t hst => hjoint (f.symm a) (f.symm b) (fun h => hab (f.symm.injective h)) s t hst)
    Z A H hZa hZc hAc hHa hHc hZI
  have henergy t ω : energy Z t ω = rowEnergy (M t ω) i :=
    e.symm.sum_comp (fun c => rowCoordinates (M t ω) i c ^ 2)
  have hdrift t ω : energyDrift Z A H t ω =
      ((Fintype.card n : ℝ) - 2*ν) * rowEnergy (M t ω) i := by
    change (∑ k, (Z k t ω * A k t ω + Z k t ω * A k t ω + ∑ a, H k a t ω * H k a t ω)) = _
    have hn k : (∑ a, H k a t ω * H k a t ω) =
        ∑ a : n × n × Bool, rowDiffusion a (rowCoordinates (M t ω) i) (e.symm k) *
          rowDiffusion a (rowCoordinates (M t ω) i) (e.symm k) := by
      simpa only [H] using f.symm.sum_comp (fun a =>
        rowDiffusion a (rowCoordinates (M t ω) i) (e.symm k) *
          rowDiffusion a (rowCoordinates (M t ω) i) (e.symm k))
    simp_rw [hn]
    have he := e.symm.sum_comp (fun c => rowCoordinates (M t ω) i c * (-ν * rowCoordinates (M t ω) i c) +
      rowCoordinates (M t ω) i c * (-ν * rowCoordinates (M t ω) i c) +
        ∑ a : n × n × Bool, rowDiffusion a (rowCoordinates (M t ω) i) c *
          rowDiffusion a (rowCoordinates (M t ω) i) c)
    exact he.trans (rowEnergy_drift_identity ν _)
  have hq a : energyDiffusion Z H a = fun t ω => rowEnergyNoise (f.symm a) (rowCoordinates (M t ω) i) := by
    funext t ω
    simp only [energyDiffusion, finiteLinearProcess, rowEnergyNoise, Finset.mul_sum]
    simpa only [Z, H] using e.symm.sum_comp (fun c => 2 *
      (rowCoordinates (M t ω) i c * rowDiffusion (f.symm a) (rowCoordinates (M t ω) i) c))
  have hqa a : StronglyAdapted ℱ (fun t ω => rowEnergyNoise a (rowCoordinates (M t ω) i)) := fun t =>
    ((continuous_rowEnergyNoise a).comp (continuous_rowCoordinates i)).comp_stronglyMeasurable (hMa t)
  have hqc a : ∀ᵐ ω ∂P, Continuous (fun t => rowEnergyNoise a (rowCoordinates (M t ω) i)) :=
    hMc.mono fun _ hc => ((continuous_rowEnergyNoise a).comp (continuous_rowCoordinates i)).comp hc
  have hqIto a := continuousLocalIto_eq_of_integrand_eq (hB (f.symm a)) ℱ (hBa (f.symm a))
    (hind (f.symm a)) _ _ (energyDiffusion_adapted ℱ Z H hZa hHa a) (hqa (f.symm a))
    (energyDiffusion_continuous Z H hZc hHc a) (hqc (f.symm a)) (hq a)
  refine ⟨hqa, hqc, ?_⟩
  filter_upwards [hE] with ω he
  intro T
  have h := he T
  simp_rw [henergy, hdrift] at h
  rw [← f.symm.sum_comp]
  apply h.trans
  exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (hqIto a) T) ω

end MatrixBougerol.MultiplicativeRowEnergy
