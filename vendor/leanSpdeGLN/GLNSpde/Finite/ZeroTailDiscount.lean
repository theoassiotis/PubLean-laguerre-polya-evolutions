module

public import GLNSpde.Finite.ZeroTailLocalIntegral

/-! A scalar drift upper bound in an actual finite-driver SDE keeps its
nonnegative solution at zero when the initial value is zero. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

/-- Deterministic exponential discount of an actual scalar SDE retains
its drift remainder and its original Brownian stochastic integrals. -/
theorem discounted_scalar_residual (c : ℝ) (hB : isBrownianFamily P F B)
    (S b : Process Ω ℝ) (hSa : StronglyAdapted F S)
    (hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω))
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hSI : ∀ T, (fun ω => S T ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j (K j) (hKa j) (hKc j) T ω) :
    ∀ᵐ ω ∂P, ∀ T, expScale (-c) S T ω - S 0 ω =
      (∑ j, driverIto hB j (expScale (-c) (K j))
        (expScale_adapted F (-c) (K j) (hKa j))
        (expScale_continuous (-c) (K j) (hKc j)) T ω) +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (-c * r.toNNReal) *
        (b r.toNNReal ω - c * S r.toNNReal ω) := by
  let E : Process Ω ℝ := fun t _ => Real.exp (-c * t)
  let a : Process Ω ℝ := fun t ω => -c * E t ω
  let O : Process Ω ℝ := fun _ _ => 0
  have hEc₀ : Continuous (fun t : Time => Real.exp (-c * (t : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hEa : StronglyAdapted F E := fun _ => stronglyMeasurable_const
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) := ae_of_all _ fun _ => hEc₀
  have hOa : StronglyAdapted F O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := ae_of_all _ fun _ => continuous_const
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    ae_of_all _ fun _ s t => ((continuous_const.mul hEc₀).comp continuous_real_toNNReal).intervalIntegrable s t
  let Ba := isBrownianFamily_stronglyAdapted hB
  let hind := isBrownianFamily_increment_indep hB
  have hOz (j : Fin n) :=
    continuousLocalIto_of_zero (hB.2.2.1 j) F (Ba j) (hind j) O hOa hOc (fun _ _ => rfl)
  have hEI (T : Time) :
      (fun ω => E T ω - E 0 ω - ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j O hOa hOc T ω := by
    filter_upwards [ae_all_iff.mpr hOz] with ω hω
    simp only [E, a, NNReal.coe_zero, mul_zero, Real.exp_zero, integral_exp_drift,
      sub_self, driverIto, hω, Finset.sum_const_zero]
  have hp := MatrixBougerol.ContinuousFiniteDriverItoProduct.continuous_finite_driver_product_ito
    (fun j t ω => B j ω t) hB.2.2.1 F Ba hind
    (fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ s t hst => isBrownianFamily_joint_increment_indep hB i j s t hst)
    E S a b hEa hSa hEc hSc ha hb
    (fun _ => O) K (fun _ => hOa) hKa (fun _ => hOc) hKc hEI hSI
  have hno (j : Fin n) := continuousLocalIto_of_zero (hB.2.2.1 j) F (Ba j) (hind j)
    (fun t ω => S t ω * O t ω) (fun t => (hSa t).mul (hOa t))
    (by filter_upwards [hSc, hOc] with ω hS hO; exact hS.mul hO) (fun _ _ => mul_zero _)
  filter_upwards [hp, ae_all_iff.mpr hno] with ω hpω hnω
  intro T
  have he : (fun r : ℝ => E r.toNNReal ω * b r.toNNReal ω + S r.toNNReal ω * a r.toNNReal ω +
      ∑ j, O r.toNNReal ω * K j r.toNNReal ω) = (fun r : ℝ => Real.exp (-c * r.toNNReal) *
        (b r.toNNReal ω - c * S r.toNNReal ω)) := by
    funext r
    simp only [a, E, O, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  have hzero : (∑ j, weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) S O hSa hOa hSc hOc T ω) = 0 :=
    Finset.sum_eq_zero fun j _ => hnω j T
  have h := hpω T
  rw [he, hzero, add_zero] at h
  have hE0 : E 0 ω = 1 := by simp [E]
  rw [hE0, one_mul] at h
  have heq : (∑ j, weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) E (K j)
      hEa (hKa j) hEc (hKc j) T ω) = ∑ j,
      driverIto hB j (expScale (-c) (K j)) (expScale_adapted F (-c) (K j) (hKa j))
        (expScale_continuous (-c) (K j) (hKc j)) T ω := by
    apply Finset.sum_congr rfl
    intro j _
    have hj : weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) E (K j) hEa (hKa j) hEc (hKc j) =
        driverIto hB j (expScale (-c) (K j)) (expScale_adapted F (-c) (K j) (hKa j))
          (expScale_continuous (-c) (K j) (hKc j)) := by
      unfold weightedLocalIto driverIto
      apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
      rfl
    exact congrFun (congrFun hj T) ω
  rw [heq] at h
  change Real.exp (-c * (T : ℝ)) * S T ω - S 0 ω = _
  change Real.exp (-c * (T : ℝ)) * S T ω - S 0 ω = _ at h
  linarith only [h]

/-- A nonnegative scalar solution with drift bounded above by `c*S` stays
at zero from its zero start. Its continuous noise amplitudes are localized
by the supplied sequence of actual stopping times. -/
theorem scalarIto_eq_zero_of_nonneg_drift_le (c : ℝ) (hB : isBrownianFamily P F B)
    (S b : Process Ω ℝ) (hSa : StronglyAdapted F S)
    (hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω))
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hSI : ∀ T, (fun ω => S T ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j (K j) (hKa j) (hKc j) T ω)
    (hSnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ S t ω) (hS0 : S 0 =ᵐ[P] 0)
    (hle : ∀ᵐ ω ∂P, ∀ t, b t ω ≤ c * S t ω)
    (τ : ℕ → Ω → Time)
    (hτ : ∀ k, IsStoppingTime F (fun ω => (τ k ω : WithTop Time)))
    (hbound : ∀ k, ∃ N : ℕ, ∀ᵐ ω ∂P, 0 < τ k ω →
      ∀ j t, t ≤ τ k ω → ‖expScale (-c) (K j) t ω‖ ≤ (N : ℝ))
    (hexhaust : ∀ ω (t : Time), ∀ᶠ k in atTop, t ≤ τ k ω) :
    ∀ᵐ ω ∂P, ∀ t, S t ω = 0 := by
  let H := fun j => expScale (-c) (K j)
  let hHa := fun j => expScale_adapted F (-c) (K j) (hKa j)
  let hHc := fun j => expScale_continuous (-c) (K j) (hKc j)
  have hdisc := discounted_scalar_residual c hB S b hSa hSc hb K hKa hKc hSI
  have hI : ∀ᵐ ω ∂P, ∀ T, (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (-c * r.toNNReal) *
      (b r.toNNReal ω - c * S r.toNNReal ω)) ≤ 0 := by
    filter_upwards [hle] with ω hω T
    exact integral_nonpos fun r => mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (sub_nonpos.mpr (hω _))
  have hMnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ ∑ j, driverIto hB j (H j) (hHa j) (hHc j) t ω := by
    filter_upwards [hdisc, hS0, hSnonneg, hI] with ω hd h0 hn hi t
    have hd' := hd t
    change S 0 ω = 0 at h0
    rw [h0, sub_zero] at hd'
    have hSn : 0 ≤ expScale (-c) S t ω := mul_nonneg (Real.exp_nonneg _) (hn t)
    linarith only [hd', hSn, hi t]
  have hz := finiteItoSum_eq_zero_of_nonneg hB H hHa hHc hMnonneg τ hτ hbound hexhaust
  filter_upwards [hdisc, hz, hS0, hSnonneg, hI] with ω hd hzω h0 hn hi t
  have hd' := hd t
  change S 0 ω = 0 at h0
  rw [h0, sub_zero, hzω t, zero_add] at hd'
  have hSn : 0 ≤ expScale (-c) S t ω := mul_nonneg (Real.exp_nonneg _) (hn t)
  have hzero : expScale (-c) S t ω = 0 := le_antisymm (hd'.trans_le (hi t)) hSn
  exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)

end GLNSpde
