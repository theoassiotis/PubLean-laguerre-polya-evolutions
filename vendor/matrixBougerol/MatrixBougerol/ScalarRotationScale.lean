module

public import MatrixBougerol.DeterministicExponentialIto
public import MatrixBougerol.ContinuousPredictableL2

/-! Genuine exponential cancellation of a scalar linear drift and finite energy. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.DeterministicExponentialIto
open MatrixBougerol.ContinuousFiniteDriverItoProduct MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.ScalarRotationScale

set_option backward.isDefEq.respectTransparency false in
/-- A finite-horizon deterministic exponential bound proves actual product-L²
membership, although the exponential has no global amplitude bound. -/
theorem expScale_horizon_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (c : ℝ) (hc : 0 ≤ c) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    MemLp (horizonIntegrand (expScale c K) T) 2 (volume.prod P) := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (c * min t T) * K t ω
  have hLa : StronglyAdapted ℱ L := fun t => (hKa t).const_mul _
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := by
    filter_upwards [hKc] with ω hk
    exact (Real.continuous_exp.comp (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).mul hk
  let D : ℝ≥0 := ⟨Real.exp (c * T) * C, mul_nonneg (Real.exp_pos _).le C.coe_nonneg⟩
  have hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (D : ℝ) := by
    filter_upwards [hKb] with ω hk
    intro t
    dsimp only [L, D]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show ((min t T : ℝ≥0) : ℝ) ≤ T from min_le_right _ _) hc)) (hk t) (norm_nonneg _)
      (Real.exp_pos _).le
  have heq : horizonIntegrand L T = horizonIntegrand (expScale c K) T := by
    funext z
    by_cases hz : z ∈ itoTimeWindow T
    · have hle : z.1.toNNReal ≤ T := by
        change (0 : ℝ) < z.1 ∧ z.1 ≤ (T : ℝ) at hz
        exact (Real.toNNReal_le_iff_le_coe).mpr hz.2
      simp only [horizonIntegrand, indicator_of_mem hz, L, expScale, min_eq_left hle]
    · simp only [horizonIntegrand, indicator_of_notMem hz]
  rw [← heq]
  exact horizonIntegrand_memLp_two ℱ L hLa hLc D T hLb

set_option backward.isDefEq.respectTransparency false in
/-- The actual full Itô product rule cancels a negative scalar linear drift. -/
theorem expScale_cancelDrift_sde
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), -c * X u.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω) :
    ∀ᵐ ω ∂P, ∀ T, expScale c X T ω - expScale c X 0 ω =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (expScale c (K j))
        (expScale_adapted ℱ c (K j) (hKa j)) (expScale_continuous c (K j) (hKc j)) T ω := by
  let E : ℝ≥0 → Ω → ℝ := fun t _ => Real.exp (c * t)
  let D : ℝ≥0 → Ω → ℝ := fun t ω => c * E t ω
  let A : ℝ≥0 → Ω → ℝ := fun t ω => -c * X t ω
  let O : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hEa : StronglyAdapted ℱ E := fun _ => stronglyMeasurable_const
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) :=
    Eventually.of_forall fun _ => Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hOa : StronglyAdapted ℱ O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := Eventually.of_forall fun _ => continuous_const
  have hD : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => D u.toNNReal ω) volume s t :=
    Eventually.of_forall fun _ s t =>
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).comp
        continuous_real_toNNReal).intervalIntegrable s t
  have hA : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => A u.toNNReal ω) volume s t :=
    hXc.mono fun _ hx s t => ((continuous_const.mul hx).comp continuous_real_toNNReal).intervalIntegrable s t
  have hOz j := continuousLocalIto_of_zero (hB j) ℱ (hBa j) (hind j) O hOa hOc (fun _ _ => rfl)
  have hEI S : (fun ω => E S ω - E 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ), D u.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) O hOa hOc S ω := by
    filter_upwards [ae_all_iff.mpr hOz] with ω hω
    simp only [E, D, NNReal.coe_zero, mul_zero, Real.exp_zero, integral_exp_drift,
      hω, Finset.sum_const_zero]
    ring
  have hp := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    E X D A hEa hXa hEc hXc hD hA (fun _ => O) K (fun _ => hOa) hKa
    (fun _ => hOc) hKc hEI hXI
  have hno j := continuousLocalIto_of_zero (hB j) ℱ (hBa j) (hind j)
    (fun t ω => X t ω * O t ω) (fun t => (hXa t).mul (hOa t))
    (by filter_upwards [hXc, hOc] with ω hx ho; exact hx.mul ho) (fun _ _ => mul_zero _)
  filter_upwards [hp, ae_all_iff.mpr hno] with ω hpω hnω
  intro T
  have h := hpω T
  have hd : (fun u : ℝ => E u.toNNReal ω * A u.toNNReal ω + X u.toNNReal ω * D u.toNNReal ω +
      ∑ j, O u.toNNReal ω * K j u.toNNReal ω) = fun _ => (0 : ℝ) := by
    funext u
    simp only [O, A, D, E, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  rw [hd, integral_zero, zero_add] at h
  have hz : ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) X O hXa hOa hXc hOc T ω = 0 :=
    Finset.sum_eq_zero fun j _ => hnω j T
  rw [hz, add_zero] at h
  exact h

end MatrixBougerol.ScalarRotationScale
