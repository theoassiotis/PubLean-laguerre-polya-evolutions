module

public import MatrixBougerol.JointMultiplicativeProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual multiplication of a zero-drift Itô process by exp(c t). No global
amplitude or moment bound is imposed on the exponential or the process. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.JointMultiplicativeProduct
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.LocalFiniteDriverItoSums

namespace MatrixBougerol.DeterministicExponentialIto

noncomputable def expScale {Ω : Type*} (c : ℝ) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => Real.exp (c * t) * X t ω

lemma expScale_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (expScale c X) := fun t => (hXa t).const_mul _

lemma expScale_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => expScale c X t ω) :=
  hXc.mono fun _ hc => (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul hc

lemma integral_exp_drift (c : ℝ) (T : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ) (T : ℝ), c * Real.exp (c * (u.toNNReal : ℝ))) = Real.exp (c * T) - 1 := by
  have he : (∫ u in (0 : ℝ)..(T : ℝ), c * Real.exp (c * u)) = Real.exp (c * T) - Real.exp (c * 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.exp (c * u))
    · intro u _
      simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id u).const_mul c).exp
    · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at he
  calc
    _ = ∫ u in Ioc (0 : ℝ) (T : ℝ), c * Real.exp (c * u) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp only
      rw [Real.coe_toNNReal u hu.1.le]
    _ = _ := he
    _ = _ := by rw [mul_zero, Real.exp_zero]

lemma continuousLocalIto_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (hK0 : ∀ t ω, K t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc t ω = 0 := by
  filter_upwards [continuousLocalIto_add_eq_zero hB ℱ hBa hind K K hKa hKa hKc hKc
    (fun t ω => by rw [hK0]; ring)] with ω hω
  intro t
  linarith [hω t]

set_option backward.isDefEq.respectTransparency false in
/-- Deterministic exponential restoration of a constant linear drift, proved
from the actual unrestricted finite-driver Itô product formula. -/
theorem expScale_zeroDrift_sde
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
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
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω) :
    ∀ᵐ ω ∂P, ∀ T,
      expScale c X T ω - expScale c X 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), c * expScale c X u.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (expScale c (K j))
        (expScale_adapted ℱ c (K j) (hKa j)) (expScale_continuous c (K j) (hKc j)) T ω := by
  let E : ℝ≥0 → Ω → ℝ := fun t _ => Real.exp (c * t)
  let D : ℝ≥0 → Ω → ℝ := fun t ω => c * E t ω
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
  have hOd : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => O u.toNNReal ω) volume s t :=
    Eventually.of_forall fun _ s t => continuous_const.intervalIntegrable s t
  have hOz j := continuousLocalIto_of_zero (hB j) ℱ (hBa j) (hind j) O hOa hOc (fun _ _ => rfl)
  have hEI S : (fun ω => E S ω - E 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ), D u.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) O hOa hOc S ω := by
    filter_upwards [ae_all_iff.mpr hOz] with ω hω
    simp only [E, D, NNReal.coe_zero, mul_zero, Real.exp_zero, integral_exp_drift,
      hω, Finset.sum_const_zero]
    ring
  have hYI S : (fun ω => X S ω - X 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ), O u.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω := by
    simpa only [O, integral_zero, sub_zero] using hXI S
  have hp := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    E X D O hEa hXa hEc hXc hD hOd (fun _ => O) K (fun _ => hOa) hKa
    (fun _ => hOc) hKc hEI hYI
  have hno j := continuousLocalIto_of_zero (hB j) ℱ (hBa j) (hind j)
    (fun t ω => X t ω * O t ω) (fun t => (hXa t).mul (hOa t))
    (by filter_upwards [hXc, hOc] with ω hx ho; exact hx.mul ho) (fun _ _ => mul_zero _)
  filter_upwards [hp, ae_all_iff.mpr hno] with ω hpω hnω
  intro T
  have h := hpω T
  have hd : (fun u : ℝ => E u.toNNReal ω * O u.toNNReal ω + X u.toNNReal ω * D u.toNNReal ω +
      ∑ j, O u.toNNReal ω * K j u.toNNReal ω) =
      fun u => c * expScale c X u.toNNReal ω := by
    funext u
    simp only [O, D, E, expScale, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    ring
  rw [hd] at h
  change expScale c X T ω - expScale c X 0 ω = _ at h
  have hz : ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) X O hXa hOa hXc hOc T ω = 0 :=
    Finset.sum_eq_zero fun j _ => hnω j T
  rw [hz, add_zero] at h
  exact (sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _)))

end MatrixBougerol.DeterministicExponentialIto
