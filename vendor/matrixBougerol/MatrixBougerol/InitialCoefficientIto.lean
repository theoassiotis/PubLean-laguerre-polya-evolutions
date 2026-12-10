module

public import MatrixBougerol.DeterministicExponentialIto

/-! Pulling an arbitrary initial measurable random coefficient through the
actual continuous local Itô integral. No amplitude or moment bound is used. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.DeterministicExponentialIto

namespace MatrixBougerol.InitialCoefficientIto

/-- An initial measurable coefficient, viewed as a constant adapted process. -/
lemma initial_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    StronglyAdapted ℱ (fun _ => ξ) :=
  fun t => hξ.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))

/-- The initial coefficient times a continuous adapted integrand is adapted. -/
lemma initial_mul_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) :
    StronglyAdapted ℱ (fun t ω => ξ ω * K t ω) :=
  fun t => (initial_adapted ℱ ξ hξ t).mul (hKa t)

lemma initial_mul_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ξ : Ω → ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => ξ ω * K t ω) :=
  hKc.mono fun _ hc => continuous_const.mul hc

/-- Pullout for the canonical continuous local integral. One probability-one
event works for every time; the initial random coefficient need not be bounded
or integrable. The Brownian increment-past condition concerns the given full
filtration, including its initial information. -/
theorem continuousLocalIto_initial_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB ℱ hBa hind (fun t ω => ξ ω * K t ω)
        (initial_mul_adapted ℱ ξ hξ K hKa) (initial_mul_continuous ξ K hKc) T ω =
          ξ ω * continuousLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  let X : ℝ≥0 → Ω → ℝ := fun _ => ξ
  let Y := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let O : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hXa : StronglyAdapted ℱ X := initial_adapted ℱ ξ hξ
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hYa : StronglyAdapted ℱ Y := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hY0 : Y 0 =ᵐ[P] 0 := continuousLocalIto_zero_time hB ℱ hBa hind K hKa hKc
  have hOa : StronglyAdapted ℱ O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hOd : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => O r.toNNReal ω) volume s t :=
    Eventually.of_forall fun _ s t => continuous_const.intervalIntegrable s t
  have hOz := continuousLocalIto_of_zero hB ℱ hBa hind O hOa hOc (fun _ _ => rfl)
  have hXI S : (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), O r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ _j : Unit, continuousLocalIto hB ℱ hBa hind O hOa hOc S ω := by
    filter_upwards [hOz] with ω hω
    simp only [X, O, integral_zero, sub_self, Fintype.sum_unique, hω S]
  have hYJ S : (fun ω => Y S ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), O r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ _j : Unit, continuousLocalIto hB ℱ hBa hind K hKa hKc S ω := by
    filter_upwards [hY0] with ω hω
    simp only [Pi.zero_apply] at hω
    simp only [O, integral_zero, hω, sub_zero, Fintype.sum_unique, Y]
  have hp := continuous_finite_driver_product_ito (fun _ : Unit => B) (fun _ => hB)
    ℱ (fun _ => hBa) (fun _ => hind)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    X Y O O hXa hYa hXc hYc hOd hOd (fun _ => O) (fun _ => K)
    (fun _ => hOa) (fun _ => hKa) (fun _ => hOc) (fun _ => hKc) hXI hYJ
  have hno := continuousLocalIto_of_zero hB ℱ hBa hind
    (fun t ω => Y t ω * O t ω) (fun t => (hYa t).mul (hOa t))
    ((hYc.and hOc).mono fun _ h => h.1.mul h.2) (fun _ _ => mul_zero _)
  filter_upwards [hp, hY0, hno] with ω hpω h0 hn
  intro T
  simp only [Pi.zero_apply] at h0
  have h := hpω T
  have hz : weightedLocalIto hB ℱ hBa hind Y O hYa hOa hYc hOc T ω = 0 := hn T
  simp only [Fintype.sum_unique, O, mul_zero, zero_mul, add_zero, zero_add, integral_zero,
    h0, sub_zero, hz] at h
  exact h.symm

/-- Simultaneous finite-family pullout, including a different initial random
coefficient in every summand. No independence between drivers is needed here:
each individual driver satisfies its increment-past condition for the same
filtration. -/
theorem continuousLocalIto_initial_mul_sum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (ξ : ι → Ω → ℝ) (hξ : ∀ j, StronglyMeasurable[ℱ 0] (ξ j))
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => ξ j ω * K j t ω)
        (initial_mul_adapted ℱ (ξ j) (hξ j) (K j) (hKa j))
        (initial_mul_continuous (ξ j) (K j) (hKc j)) T ω) =
      ∑ j, ξ j ω * continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (K j) (hKa j) (hKc j) T ω := by
  filter_upwards [ae_all_iff.mpr (fun j => continuousLocalIto_initial_mul (hB j) ℱ
    (hBa j) (hind j) (ξ j) (hξ j) (K j) (hKa j) (hKc j))] with ω hω
  intro T
  exact Finset.sum_congr rfl fun j _ => hω j T

/-- A common initial measurable coefficient factors out of a finite sum of
canonical continuous local integrals, simultaneously at every time. -/
theorem continuousLocalIto_common_initial_mul_sum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => ξ ω * K j t ω)
        (initial_mul_adapted ℱ ξ hξ (K j) (hKa j))
        (initial_mul_continuous ξ (K j) (hKc j)) T ω) =
      ξ ω * ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (K j) (hKa j) (hKc j) T ω := by
  filter_upwards [continuousLocalIto_initial_mul_sum B hB ℱ hBa hind (fun _ => ξ)
    (fun _ => hξ) K hKa hKc] with ω hω
  intro T
  exact (hω T).trans (Finset.mul_sum ..).symm

end MatrixBougerol.InitialCoefficientIto
