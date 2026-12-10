module

public import MatrixBougerol.MultiplicativeRowEnergy
public import MatrixBougerol.PositiveGeometricEnergyRate
public import MatrixBougerol.RowNormDecay
public import MatrixBougerol.RowNormDecayEnvelope

/-! Actual multiplicative row and operator-norm logarithmic rates, obtained
without singular-value SDEs, eigenvalue asymptotics, or moment assumptions. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixItoProduct

namespace MatrixBougerol.MultiplicativeRowEnergy

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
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
  (hunit : ∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω))

include hcross hjoint hMI hunit

/-- The exact continuous-time row-energy rate for any actual invertible
multiplicative solution with drift `-ν M`. All scalar log and martingale
inputs are produced from its genuine SDE. -/
theorem multiplicative_row_log_rate :
    ∀ᵐ ω ∂P, ∀ i, Tendsto
      (fun t : ℝ≥0 => Real.log (rowEnergy (M t ω) i) / (t : ℝ)) atTop
      (𝓝 ((Fintype.card n : ℝ) - 1 - 2*ν)) := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨hqa,hqc,hRI⟩ := multiplicative_row_energy_sde B hB ℱ hBa hind hcross hjoint ν M hMa hMc hMI i
  have hRa : StronglyAdapted ℱ (fun t ω => rowEnergy (M t ω) i) := fun t =>
    (continuous_rowEnergy i).comp_stronglyMeasurable (hMa t)
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => rowEnergy (M t ω) i) :=
    hMc.mono fun _ hc => (continuous_rowEnergy i).comp hc
  have hp : ∀ᵐ ω ∂P, ∀ t, 0 < rowEnergy (M t ω) i :=
    hunit.mono fun _ hu t => rowEnergy_pos_of_isUnit _ (hu t) i
  have he : ∀ᵐ ω ∂P, ∀ t, (∑ a, rowEnergyNoise a (rowCoordinates (M t ω) i) *
      rowEnergyNoise a (rowCoordinates (M t ω) i)) = 2 * rowEnergy (M t ω) i ^ 2 := by
    apply Eventually.of_forall
    intro ω t
    simpa only [rowEnergy, pow_two] using rowEnergyNoise_sum_sq (rowCoordinates (M t ω) i)
  have h := PositiveGeometricEnergy.positive_geometric_log_rate B hB ℱ hBa hind hcross hjoint
    ((Fintype.card n : ℝ)-2*ν) (fun t ω => rowEnergy (M t ω) i) hRa hRc
    (fun a t ω => rowEnergyNoise a (rowCoordinates (M t ω) i)) hqa hqc
    (fun T => hRI.mono fun _ h => h T) hp he
  have heq : ((Fintype.card n : ℝ)-2*ν)-1 = (Fintype.card n : ℝ)-1-2*ν := by ring
  simpa only [heq] using h

/-- The exact operator-norm rate in Lemma 2.2, from the actual row energies.
Invertibility is the genuine process property proved by the source producer. -/
theorem multiplicative_operatorNorm_log_rate [Nonempty n] :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Real.log ‖M t ω‖ / (t : ℝ)) atTop
      (𝓝 (((Fintype.card n : ℝ)-1)/2-ν)) := by
  have hr := multiplicative_row_log_rate B hB ℱ hBa hind hcross hjoint ν M hMa hMc hMI hunit
  filter_upwards [hr,hunit] with ω hrow hu
  have h := RowNormDecay.operatorNorm_log_rate_of_rowEnergy (fun t => M t ω)
    ((Fintype.card n : ℝ)-1-2*ν)
    (fun i t => rowEnergy_pos_of_isUnit _ (hu t) i) hrow
  have heq : ((Fintype.card n : ℝ)-1-2*ν)/2 = ((Fintype.card n : ℝ)-1)/2-ν := by ring
  simpa only [heq] using h

/-- The exact source threshold yields an actual eventual exponential envelope
with a produced strictly positive exponent, without a moment bound. -/
theorem multiplicative_eventual_exponential_decay [Nonempty n]
    (hν : ((Fintype.card n : ℝ)-1)/2 < ν) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ‖M t ω‖ ≤ Real.exp (-c * (t : ℝ)) := by
  have hr := multiplicative_row_log_rate B hB ℱ hBa hind hcross hjoint ν M hMa hMc hMI hunit
  filter_upwards [hr,hunit] with ω hrow hu
  exact RowNormDecay.exponential_decay_of_rowEnergy (fun t => M t ω)
    ((Fintype.card n : ℝ)-1-2*ν)
    (fun i t => rowEnergy_pos_of_isUnit _ (hu t) i) hrow (by linarith)

/-- A fixed deterministic decay rate and a produced path-dependent global
envelope constant; no moment of this random constant is assumed. -/
theorem multiplicative_global_exponential_envelope [Nonempty n]
    (hν : ((Fintype.card n : ℝ)-1)/2 < ν) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
      ‖M t ω‖ ≤ C * Real.exp (-((2*ν-(Fintype.card n : ℝ)+1)/4) * (t : ℝ)) := by
  have hr := multiplicative_row_log_rate B hB ℱ hBa hind hcross hjoint ν M hMa hMc hMI hunit
  have h := RowNormDecayEnvelope.ae_global_envelope_of_rowEnergy P M hMc
    ((Fintype.card n : ℝ)-1-2*ν)
    (fun i => hunit.mono fun _ hu t => rowEnergy_pos_of_isUnit _ (hu t) i)
    (fun i => hr.mono fun _ h => h i) (by linarith)
  have heq : -((Fintype.card n : ℝ)-1-2*ν)/4 = (2*ν-(Fintype.card n : ℝ)+1)/4 := by ring
  simpa only [heq] using h

end MatrixBougerol.MultiplicativeRowEnergy
