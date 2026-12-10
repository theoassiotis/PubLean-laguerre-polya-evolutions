module

public import LaguerrePolyaEvolutions.PositiveDualGenerator
public import InterlacingDiffusions.Analysis.C12Cutoff
import GLNSpde.Finite.ParticleIto
import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
import InterlacingDiffusions.Stochastic.TimeDependentItoC12Canonical
import LaguerreEvolution.Internal.JacobiClosedGapExit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
import MatrixBougerol.ContinuousFiniteDriverItoProduct
import MatrixBougerol.DeterministicExponentialIto

/-! The backward Itô calculation on compact prefixes of the positive finite dual,
after equation (49) of arXiv:2611.08073v1. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology
open GLNSpde GLNSpde.Draft
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto

namespace LaguerrePolyaEvolutions

/-- The real spatial part of the positive dual generator on the two supplied jets. -/
def positiveDualRealGenerator {n : ℕ} (θ : ℝ) (x : Fin n → ℝ)
    (first second : Fin n → ℝ) : ℝ :=
  ∑ i, (x i ^ 2 / 2 * second i + glFiniteDrift θ x i * first i)

theorem positiveDualRealGenerator_eq_re {n : ℕ} (θ : ℝ) (x first second : Fin n → ℝ) :
    positiveDualRealGenerator θ x first second =
      (positiveDualGenerator θ x (fun i => (first i : ℂ)) (fun i => (second i : ℂ))).re := by
  simp only [positiveDualRealGenerator, positiveDualGenerator, Complex.re_sum, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private def reverseC12Jets {n : ℕ} {U : ℝ → (Fin n → ℝ) → ℝ} (J : C12Jets U) (T : ℝ) :
    C12Jets (fun t x => U (T - t) x) where
  time t x := -J.time (T - t) x
  space t x := J.space (T - t) x
  hessian t x := J.hessian (T - t) x
  continuous_value := J.continuous_value.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  continuous_time := (J.continuous_time.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).neg
  continuous_space := J.continuous_space.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  continuous_hessian := J.continuous_hessian.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  hasDerivAt_time t x := by
    simpa only [Function.comp_def, mul_neg_one] using
      (J.hasDerivAt_time (T - t) x).comp t ((hasDerivAt_id t).const_sub T)
  hasFDerivAt_space t x := J.hasFDerivAt_space (T - t) x
  hasFDerivAt_hessian t x := J.hasFDerivAt_hessian (T - t) x

/-- Time reversal and the derivative of the potential weight cancel the drift
of the backward test at a point satisfying (49). -/
theorem positiveDual_backward_drift_zero {n : ℕ} (θ κ : ℝ) (x : Fin n → ℝ)
    (value time weight : ℝ) (first second : Fin n → ℝ)
    (hPDE : time = positiveDualRealGenerator θ x first second +
      positiveDualPotential κ x * value) :
    weight * (-time + positiveDualRealGenerator θ x first second) +
      value * (weight * positiveDualPotential κ x) = 0 := by
  rw [hPDE]
  ring

/-- The variable Feynman–Kac weight has finite variation with the derivative
prescribed by the positive dual potential. -/
theorem positiveDualWeight_sub_one_eq_integral {n : ℕ} (κ : ℝ)
    (p : Path (Fin n → ℝ)) (t : Time) :
    positiveDualWeight κ p t - 1 =
      ∫ r in Ioc (0 : ℝ) (t : ℝ),
        positiveDualWeight κ p r.toNNReal * positiveDualPotential κ (p r.toNNReal) := by
  let f : ℝ → ℝ := fun r => positiveDualPotential κ (p r.toNNReal)
  let v : ℝ → ℝ := fun r => Real.exp (∫ u in (0 : ℝ)..r, f u)
  have hf : Continuous f :=
    (continuous_positiveDualPotential κ).comp (p.continuous.comp continuous_real_toNNReal)
  have hv (r : ℝ) : HasDerivAt v (v r * f r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).exp
  have he (r : ℝ) (hr : 0 ≤ r) : v r = positiveDualWeight κ p r.toNNReal := by
    simp only [v, positiveDualWeight, timeIntegral, Real.coe_toNNReal r hr, f]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hv r) ((continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt).mul hf
      |>.intervalIntegrable (0 : ℝ) (t : ℝ))
  rw [intervalIntegral.integral_of_le t.coe_nonneg, he _ t.coe_nonneg, he 0 le_rfl] at hI
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, positiveDualWeight_zero] at hI
  rw [← hI]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrArg (fun a => a * f r) (he r hr.1.le)

section Realisation

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

private def positiveDualTestDrift {V : ℝ → (Fin n → ℝ) → ℝ}
    (θ : ℝ) (J : C12Jets V) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  J.time t x + positiveDualRealGenerator θ x
    (fun i => J.partial i t x) (fun i => J.secondPartial i i t x)

private theorem positiveDualTestDrift_intervalIntegrable
    {V : ℝ → (Fin n → ℝ) → ℝ} (θ : ℝ) (J : C12Jets V)
    (p : Path (Fin n → ℝ))
    (hb : ∀ i s t, IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (p r.toNNReal) i) volume s t)
    (s t : ℝ) :
    IntervalIntegrable (fun r : ℝ => positiveDualTestDrift θ J r.toNNReal (p r.toNNReal))
      volume s t := by
  have hc : Continuous (fun r : ℝ => ((r.toNNReal : ℝ), p r.toNNReal)) :=
    (NNReal.continuous_coe.prodMk p.continuous).comp continuous_real_toNNReal
  apply ((J.continuous_time.comp hc).intervalIntegrable s t).add
  have hi (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
      p r.toNNReal i ^ 2 / 2 * J.secondPartial i i r.toNNReal (p r.toNNReal) +
        glFiniteDrift θ (p r.toNNReal) i * J.partial i r.toNNReal (p r.toNNReal)) volume s t := by
    have hx := ((continuous_apply i).comp p.continuous).comp continuous_real_toNNReal
    exact (((hx.pow 2).div_const 2).mul ((J.continuous_secondPartial i i).comp hc)
      |>.intervalIntegrable s t).add
      ((hb i s t).mul_continuousOn ((J.continuous_partial i).comp hc).continuousOn)
  convert IntervalIntegrable.sum Finset.univ (fun i _ => hi i) using 1
  ext r
  simp only [positiveDualRealGenerator, Finset.sum_apply]

private theorem integral_positiveDualTestDrift
    {V : ℝ → (Fin n → ℝ) → ℝ} (θ : ℝ) (J : C12Jets V)
    (p : Path (Fin n → ℝ)) (T : Time)
    (hb : ∀ i s t, IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (p r.toNNReal) i) volume s t) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), positiveDualTestDrift θ J r.toNNReal (p r.toNNReal)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), J.time r.toNNReal (p r.toNNReal)) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        J.partial i r.toNNReal (p r.toNNReal) * glFiniteDrift θ (p r.toNNReal) i) +
      (1 / 2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        J.secondPartial i i r.toNNReal (p r.toNNReal) * (p r.toNNReal i) ^ 2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let D : ℝ → ℝ := fun r => J.time r.toNNReal (p r.toNNReal)
  let A : Fin n → ℝ → ℝ := fun i r => J.partial i r.toNNReal (p r.toNNReal) * glFiniteDrift θ (p r.toNNReal) i
  let Q : Fin n → ℝ → ℝ := fun i r => J.secondPartial i i r.toNNReal (p r.toNNReal) * (p r.toNNReal i) ^ 2
  have hc : Continuous (fun r : ℝ => ((r.toNNReal : ℝ), p r.toNNReal)) :=
    (NNReal.continuous_coe.prodMk p.continuous).comp continuous_real_toNNReal
  have hD : Integrable D μ :=
    ((J.continuous_time.comp hc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA (i) : Integrable (A i) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hb i 0 T).continuousOn_mul ((J.continuous_partial i).comp hc).continuousOn)
  have hQ (i) : Integrable (Q i) μ := by
    have hx := ((continuous_apply i).comp p.continuous).comp continuous_real_toNNReal
    exact ((((J.continuous_secondPartial i i).comp hc).mul (hx.pow 2)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have heq (r : ℝ) :
      positiveDualTestDrift θ J r.toNNReal (p r.toNNReal) =
        D r + (∑ i, A i r) + (1 / 2 : ℝ) * ∑ i, Q i r := by
    rw [positiveDualTestDrift, positiveDualRealGenerator, Finset.sum_add_distrib, Finset.mul_sum]
    dsimp only [Q, A, D]
    rw [add_assoc, add_comm (∑ i, J.partial i _ _ * _)]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  simp_rw [heq]
  change (∫ r, (D r + ∑ i, A i r) + (1 / 2 : ℝ) * ∑ i, Q i r ∂μ) = _
  have hAs := integrable_finsetSum Finset.univ (fun i _ => hA i)
  have hQs := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  have ho := integral_add (hD.add hAs) (hQs.const_mul (1 / 2 : ℝ))
  have hi := integral_add hD hAs
  simp only [Pi.add_apply] at ho hi
  rw [ho, hi, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hA i),
    integral_finsetSum Finset.univ (fun i _ => hQ i)]

set_option backward.isDefEq.respectTransparency false in
private theorem positiveDual_c12_residual (θ : ℝ) (Y : Ω → Path (Fin n → ℝ))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t)) (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t, IntervalIntegrable (fun r : ℝ =>
      glFiniteDrift θ (Y ω r.toNNReal) i) volume 0 (t : ℝ))
    (hdyadic : ∀ i (t : Time), TendstoInMeasure P
      (fun k => itoSum (fun r ω => Y ω r i) (fun r ω => B i ω r) t k) atTop
      (fun ω => Y ω t i - Y ω 0 i - timeIntegral (fun r => glFiniteDrift θ (Y ω r) i) t))
    {V : ℝ → (Fin n → ℝ) → ℝ} (J : C12Jets V)
    (hV : HasCompactSupport (uncurry V)) :
    ∃ L : Fin n → Process Ω ℝ, ∃ (hLa : ∀ i, StronglyAdapted F (L i))
      (hLc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => L i t ω)),
      L = (fun i (t : Time) ω => J.partial i t (Y ω t) * Y ω t i) ∧
      ∀ᵐ ω ∂P, ∀ T : Time,
        V T (Y ω T) - V 0 (Y ω 0) -
            (∫ r in Ioc (0 : ℝ) (T : ℝ), positiveDualTestDrift θ J r.toNNReal (Y ω r.toNNReal)) =
          ∑ i, driverIto hB i (L i) (hLa i) (hLc i) T ω := by
  let X : Process Ω (Fin n → ℝ) := fun t ω => Y ω t
  let a : Process Ω (Fin n → ℝ) := fun t ω i => glFiniteDrift θ (Y ω t) i
  let Z : Fin n → Ω → StieltjesFunction Time := fun _ _ => 0
  have hXa : StronglyAdapted F X := fun t => (hYa t).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := Eventually.of_forall fun ω => (Y ω).continuous
  have hKa (i : Fin n) : StronglyAdapted F (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hKc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω i) :=
    hXc.mono fun _ h => (continuous_apply i).comp h
  have hb : ∀ᵐ ω ∂P, ∀ i s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t :=
    hint.mono fun ω hω i s t => (hω i s).symm.trans (hω i t)
  have hXI (i : Fin n) (t : Time) := dyadicItoSum_ae_eq_continuousLocalIto
    (hB.2.2.1 i) F (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun r ω => X r ω i) (hKa i) (hKc i) t (hdyadic i t)
  obtain ⟨C, hC, h₁, h₂⟩ := J.bounded_partials_of_hasCompactSupport hV
  have hIto := timeDependent_ito_C12_finiteVariation_continuous
    (fun i t ω => B i ω t) hB.2.2.1 F (isBrownianFamily_stronglyAdapted hB)
    (isBrownianFamily_increment_indep hB)
    (fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    X a X hXa hXc (fun i => hb.mono fun ω hω => hω i) hKa hKc
    Z Z (fun _ => Eventually.of_forall fun _ => continuous_const)
    (fun _ => Eventually.of_forall fun _ => continuous_const)
    (fun i t => by
      simpa only [Z, sub_self, sub_zero, X, a, timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
        using hXI i t)
    V J (⟨C, hC⟩ : ℝ≥0) (⟨C, hC⟩ : ℝ≥0)
    (fun t x i => by
      change ‖J.partial i t x‖ ≤ C
      rw [Real.norm_eq_abs]
      exact h₁ i t x)
    (fun t x i j => by
      change ‖J.secondPartial i j t x‖ ≤ C
      rw [Real.norm_eq_abs]
      exact h₂ i j t x)
  refine ⟨c12NoiseWeight J X X, c12NoiseWeight_adapted F J X X hXa hKa,
    c12NoiseWeight_continuous P J X X hXc hKc, rfl, ?_⟩
  filter_upwards [hIto, hb] with ω hω hbω T
  have hFormula := hω T
  have hGen := integral_positiveDualTestDrift θ J (Y ω) T (hbω)
  simp only [Z, sub_self, Finset.sum_const_zero, add_zero, c12TimeIntegral, c12TimeWeight,
    c12LinearWeight, c12QuadraticWeight] at hFormula
  change V T (Y ω T) - V 0 (Y ω 0) = _ + _ + _ + _ at hFormula
  rw [hGen]
  exact sub_eq_iff_eq_add.mpr (by
    change V T (Y ω T) - V 0 (Y ω 0) = _ + _
    simpa only [driverIto, c12CanonicalIto, X, a, add_assoc] using hFormula)

set_option backward.isDefEq.respectTransparency false in
private theorem positiveDual_stopped_backward_on_realisation
    (θ κ : ℝ) (hκ : 0 ≤ κ) (Y : Ω → Path (Fin n → ℝ))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t)) (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t, IntervalIntegrable (fun r : ℝ =>
      glFiniteDrift θ (Y ω r.toNNReal) i) volume 0 (t : ℝ))
    (hdyadic : ∀ i (t : Time), TendstoInMeasure P
      (fun k => itoSum (fun r ω => Y ω r i) (fun r ω => B i ω r) t k) atTop
      (fun ω => Y ω t i - Y ω 0 i - timeIntegral (fun r => glFiniteDrift θ (Y ω r) i) t))
    (T : Time) (x : Fin n → ℝ) (hstart : ∀ᵐ ω ∂P, Y ω 0 = x)
    (hpos : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y ω t i)
    {U : ℝ → (Fin n → ℝ) → ℝ} {D K : Set (ℝ × (Fin n → ℝ))}
    (J : C12JetsOn D U) (L : C12CompactExtension J K) (hK : IsCompact K)
    (hPDE : ∀ t y, (t, y) ∈ K →
      J.time t y = positiveDualRealGenerator θ y (fun i => J.partial i t y)
        (fun i => J.secondPartial i i t y) + positiveDualPotential κ y * U t y)
    (ρ : Ω → Time) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop Time)))
    (hρT : ∀ ω, ρ ω ≤ T)
    (hprefix : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ((T : ℝ) - (t : ℝ), Y ω t) ∈ K) :
    Integrable (fun ω => positiveDualWeight κ (Y ω) (ρ ω) *
      U ((T : ℝ) - (ρ ω : ℝ)) (Y ω (ρ ω))) P ∧
    (∫ ω, positiveDualWeight κ (Y ω) (ρ ω) *
      U ((T : ℝ) - (ρ ω : ℝ)) (Y ω (ρ ω)) ∂P) = U T x := by
  let V (t : ℝ) (y : Fin n → ℝ) := L.value ((T : ℝ) - t) y
  let Jb : C12Jets V := reverseC12Jets L.jets T
  have hV : HasCompactSupport (uncurry V) := by
    let e : (ℝ × (Fin n → ℝ)) ≃ₜ (ℝ × (Fin n → ℝ)) :=
      (Homeomorph.subLeft (T : ℝ)).prodCongr (Homeomorph.refl _)
    exact L.hasCompactSupport_value.comp_homeomorph e
  let E : Process Ω ℝ := fun t ω => positiveDualWeight κ (Y ω) t
  let S : Process Ω ℝ := fun t ω => V t (Y ω t)
  let a : Process Ω ℝ := fun t ω => E t ω * positiveDualPotential κ (Y ω t)
  let b : Process Ω ℝ := fun t ω => positiveDualTestDrift θ Jb t (Y ω t)
  let O : Process Ω ℝ := fun _ _ => 0
  have hEa : StronglyAdapted F E := fun t =>
    ((positiveDualWeight_adapted κ t).comp
      (measurable_iff_comap_le.mpr (pathFiltration_comap_le F Y hYa t))).stronglyMeasurable
  have hEc' (ω : Ω) : Continuous (fun t => E t ω) :=
    (continuous_positiveDualWeight κ).comp (continuous_const.prodMk continuous_id)
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) := Eventually.of_forall hEc'
  have hSa : StronglyAdapted F S := fun t => (Jb.continuous_value.comp_stronglyMeasurable
    (stronglyMeasurable_const.prodMk (hYa t).stronglyMeasurable))
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) := Eventually.of_forall fun ω =>
    Jb.continuous_value.comp (NNReal.continuous_coe.prodMk (Y ω).continuous)
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t := by
    exact Eventually.of_forall fun ω s t =>
      (((hEc' ω).mul ((continuous_positiveDualPotential κ).comp (Y ω).continuous)).comp
        continuous_real_toNNReal).intervalIntegrable s t
  have hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t :=
    hint.mono fun ω hω =>
      positiveDualTestDrift_intervalIntegrable θ Jb (Y ω)
        (fun i s t => (hω i s).symm.trans (hω i t))
  have hOa : StronglyAdapted F O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := Eventually.of_forall fun _ => continuous_const
  obtain ⟨H, hHa, hHc, hH, hS⟩ := positiveDual_c12_residual θ Y hYa hB hint hdyadic Jb hV
  let Ba := isBrownianFamily_stronglyAdapted hB
  let hind := isBrownianFamily_increment_indep hB
  have hOz (i : Fin n) := continuousLocalIto_of_zero (hB.2.2.1 i) F (Ba i) (hind i)
    O hOa hOc (fun _ _ => rfl)
  have hEI (u : Time) :
      (fun ω => E u ω - E 0 ω - ∫ r in Ioc (0 : ℝ) (u : ℝ), a r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j O hOa hOc u ω := by
    filter_upwards [ae_all_iff.mpr hOz] with ω hz
    change positiveDualWeight κ (Y ω) u - positiveDualWeight κ (Y ω) 0 -
      (∫ r in Ioc (0 : ℝ) (u : ℝ), a r.toNNReal ω) = _
    rw [positiveDualWeight_zero, positiveDualWeight_sub_one_eq_integral, show
      (∫ r in Ioc (0 : ℝ) (u : ℝ), a r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (u : ℝ), positiveDualWeight κ (Y ω) r.toNNReal *
          positiveDualPotential κ (Y ω r.toNNReal) from rfl, sub_self]
    simp only [driverIto, hz, Finset.sum_const_zero]
  have hSI (u : Time) :
      (fun ω => S u ω - S 0 ω - ∫ r in Ioc (0 : ℝ) (u : ℝ), b r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j (H j) (hHa j) (hHc j) u ω :=
    hS.mono fun ω hw => hw u
  have hp := MatrixBougerol.ContinuousFiniteDriverItoProduct.continuous_finite_driver_product_ito
    (fun j t ω => B j ω t) hB.2.2.1 F Ba hind
    (fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    E S a b hEa hSa hEc hSc ha hb
    (fun _ => O) H (fun _ => hOa) hHa (fun _ => hOc) hHc hEI hSI
  have hno (i : Fin n) := continuousLocalIto_of_zero (hB.2.2.1 i) F (Ba i) (hind i)
    (fun t ω => S t ω * O t ω) (fun t => (hSa t).mul (hOa t))
    ((hSc.and hOc).mono fun _ h => h.1.mul h.2) (fun _ _ => mul_zero _)
  let I (i : Fin n) := weightedLocalIto (hB.2.2.1 i) F (Ba i) (hind i)
    E (H i) hEa (hHa i) hEc (hHc i)
  have he (t : Time) (ω : Ω) (ht : ((T : ℝ) - (t : ℝ), Y ω t) ∈ K) :
      S t ω = U ((T : ℝ) - (t : ℝ)) (Y ω t) := L.eqOn_value (L.subset_neighborhood ht)
  have hdzero (t : Time) (ω : Ω) (ht : ((T : ℝ) - (t : ℝ), Y ω t) ∈ K) :
      E t ω * b t ω + S t ω * a t ω = 0 := by
    let q : ℝ := (T : ℝ) - (t : ℝ)
    let y : Fin n → ℝ := Y ω t
    have hn := L.subset_neighborhood ht
    have htJ : Jb.time t y = -J.time q y :=
      congrArg Neg.neg (L.eqOn_time hn)
    have hxJ (i : Fin n) : Jb.partial i t y = J.partial i q y :=
      congrArg (fun f : (Fin n → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) (L.eqOn_space hn)
    have hxxJ (i : Fin n) : Jb.secondPartial i i t y = J.secondPartial i i q y :=
      congrArg (fun f : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) =>
        f (Pi.single i 1) (Pi.single i 1)) (L.eqOn_hessian hn)
    change E t ω * (Jb.time t y + positiveDualRealGenerator θ y
      (fun i => Jb.partial i t y) (fun i => Jb.secondPartial i i t y)) +
      S t ω * (E t ω * positiveDualPotential κ y) = 0
    simp only [htJ, hxJ, hxxJ, he t ω ht]
    exact positiveDual_backward_drift_zero θ κ y (U q y) (J.time q y) (E t ω)
      _ _ (hPDE q y ht)
  have hPath : (fun ω => positiveDualWeight κ (Y ω) (ρ ω) *
      U ((T : ℝ) - (ρ ω : ℝ)) (Y ω (ρ ω))) =ᵐ[P]
        (fun ω => (∑ i, I i (ρ ω) ω) + U T x) := by
    filter_upwards [hp, ae_all_iff.mpr hno, hprefix, hstart] with ω hω hz hk h0
    have hd : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
      E r.toNNReal ω * b r.toNNReal ω + S r.toNNReal ω * a r.toNNReal ω +
        ∑ j, O r.toNNReal ω * H j r.toNNReal ω) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hrt := Real.toNNReal_le_iff_le_coe.mpr hr.2
      simpa only [O, zero_mul, Finset.sum_const_zero, add_zero] using
        hdzero r.toNNReal ω (hk r.toNNReal hrt)
    have hz' : (∑ j, weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j)
      S O hSa hOa hSc hOc (ρ ω) ω) = 0 :=
      Finset.sum_eq_zero fun j _ => hz j (ρ ω)
    have hsρ := he (ρ ω) ω (hk (ρ ω) le_rfl)
    have hs0 := he 0 ω (hk 0 bot_le)
    change S 0 ω = U ((T : ℝ) - (0 : Time)) (Y ω 0) at hs0
    rw [h0, NNReal.coe_zero, sub_zero] at hs0
    have h := hω (ρ ω)
    change E (ρ ω) ω * S (ρ ω) ω - E 0 ω * S 0 ω = _ + (∑ i, I i (ρ ω) ω) + _ at h
    rw [hd, hz', zero_add, add_zero, hsρ, hs0, show E 0 ω = 1 from positiveDualWeight_zero κ (Y ω),
      one_mul] at h
    exact eq_add_of_sub_eq h
  obtain ⟨C, hC, hC₁, _⟩ := L.jets.bounded_partials_of_hasCompactSupport L.hasCompactSupport_value
  have hmean (i : Fin n) :
      Integrable (fun ω => I i (ρ ω) ω) P ∧ (∫ ω, I i (ρ ω) ω ∂P) = 0 := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (((continuous_apply i).comp continuous_snd).continuousOn :
        ContinuousOn (fun z : ℝ × (Fin n → ℝ) => z.2 i) K)
    let N : ℝ≥0 := ⟨C * max M 0, mul_nonneg hC (le_max_right _ _)⟩
    apply continuousLocalIto_bounded_stopping_mean (hB.2.2.1 i) F (Ba i) (hind i)
      (fun t ω => E t ω * H i t ω) (fun t => (hEa t).mul (hHa i t))
      ((hEc.and (hHc i)).mono fun _ h => h.1.mul h.2) ρ hρ T hρT N
    filter_upwards [hprefix, hpos] with ω hk hy t ht
    have hw : ‖E t ω‖ ≤ 1 := by
      change ‖positiveDualWeight κ (Y ω) t‖ ≤ 1
      rw [Real.norm_of_nonneg (positiveDualWeight_pos κ (Y ω) t).le]
      exact positiveDualWeight_le_one hκ (Y ω) hy t
    have hH1 : ‖H i t ω‖ ≤ (N : ℝ) := by
      rw [hH, norm_mul]
      change ‖Jb.partial i t (Y ω t)‖ * ‖Y ω t i‖ ≤ C * max M 0
      exact mul_le_mul (by
        change ‖L.jets.partial i ((T : ℝ) - (t : ℝ)) (Y ω t)‖ ≤ C
        rw [Real.norm_eq_abs]
        exact hC₁ i ((T : ℝ) - (t : ℝ)) (Y ω t))
        ((hM _ (hk t ht)).trans (le_max_left _ _)) (norm_nonneg _) hC
    rw [norm_mul]
    exact (mul_le_mul hw hH1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hi := integrable_finsetSum Finset.univ (fun i _ => (hmean i).1)
  refine ⟨(hi.add (integrable_const (U T x))).congr hPath.symm, ?_⟩
  rw [integral_congr_ae hPath]
  have hsum := integral_add hi (integrable_const (U T x))
  rw [hsum, integral_finsetSum Finset.univ (fun i _ => (hmean i).1),
    Finset.sum_eq_zero (fun i _ => (hmean i).2), zero_add]
  simp

end Realisation

/-- Backward Feynman–Kac on the actual positive dual law up to any bounded stopping
time whose space-time trace lies in the compact set of the supplied local jets.
The forward equation (49) is required only at points in that compact set. -/
theorem positiveDualLaw_stopped_backward {n : ℕ}
    (θ κ : ℝ) (hκ : 0 ≤ κ) (x : StrictPositiveIncreasing n) (T : Time)
    {U : ℝ → (Fin n → ℝ) → ℝ} {D K : Set (ℝ × (Fin n → ℝ))}
    (hD : IsOpen D) (J : C12JetsOn D U) (hK : IsCompact K) (hKD : K ⊆ D)
    (hPDE : ∀ t y, (t, y) ∈ K →
      J.time t y = positiveDualRealGenerator θ y (fun i => J.partial i t y)
        (fun i => J.secondPartial i i t y) + positiveDualPotential κ y * U t y)
    (τ : Path (Fin n → ℝ) → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (hτT : ∀ p, τ p ≤ T)
    (hprefix : ∀ᵐ p ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ))),
      ∀ t ≤ τ p, ((T : ℝ) - (t : ℝ), p t) ∈ K) :
    Integrable (fun p => positiveDualWeight κ p (τ p) * U ((T : ℝ) - (τ p : ℝ)) (p (τ p)))
      (positiveDualLaw θ x : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, positiveDualWeight κ p (τ p) * U ((T : ℝ) - (τ p : ℝ)) (p (τ p))
      ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ)))) = U T x.1 := by
  obtain ⟨L⟩ := J.exists_extension hD hK hKD
  obtain ⟨Ω, m, P, F, Y, B, hY, hμ, hYa, _, hB, hint, hdyadic⟩ :=
    positiveDualLaw_solvesSDE θ x
  let : MeasurableSpace Ω := m
  let μ : Measure (Path (Fin n → ℝ)) := positiveDualLaw θ x
  have hmap : (P : Measure Ω).map Y = μ := hμ
  have hYa' (t : Time) : Measurable[F t] (fun ω => Y ω t) := by
    rw [BorelSpace.measurable_eq (α := Fin n → ℝ)]
    exact hYa t
  let ρ := τ ∘ Y
  have hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop Time)) := by
    intro t
    exact pathFiltration_comap_le F Y hYa' t _ ⟨_, hτ t, rfl⟩
  have hstart : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = x.1 := by
    have hp : ∀ᵐ p ∂μ, p 0 = x.1 := positiveDualLaw_start θ x
    rw [← hmap] at hp
    exact ae_of_ae_map hY.aemeasurable hp
  have hpos : ∀ᵐ ω ∂(P : Measure Ω), ∀ t i, 0 ≤ Y ω t i := by
    have hp := positiveDualLaw_strict θ x
    rw [← hμ] at hp
    exact (ae_of_ae_map hY.aemeasurable hp).mono (fun _ hp t i => ((hp t).2 i).le)
  have hpre : ∀ᵐ ω ∂(P : Measure Ω), ∀ t ≤ ρ ω, ((T : ℝ) - (t : ℝ), Y ω t) ∈ K :=
    ae_of_ae_map hY.aemeasurable (hμ.symm ▸ hprefix)
  have hreal := positiveDual_stopped_backward_on_realisation θ κ hκ Y hYa' hB hint hdyadic T
    x.1 hstart hpos J L hK hPDE ρ (hρ) (fun ω => hτT (Y ω)) hpre
  have hτm : Measurable τ := by
    have hc : Measurable (fun p => (τ p : WithTop Time)) :=
      (hτ.measurable_of_le (fun p => WithTop.coe_le_coe.mpr (hτT p))).mono (pathFiltration.le T) le_rfl
    simpa only [Function.comp_def, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe] using WithTop.measurable_untopA.comp hc
  let f (p : Path (Fin n → ℝ)) :=
    positiveDualWeight κ p (τ p) * U ((T : ℝ) - (τ p : ℝ)) (p (τ p))
  let g (p : Path (Fin n → ℝ)) :=
    positiveDualWeight κ p (τ p) * L.value ((T : ℝ) - (τ p : ℝ)) (p (τ p))
  have hg : Measurable g :=
    ((continuous_positiveDualWeight κ).measurable.comp (measurable_id.prodMk hτm)).mul
      (L.jets.continuous_value.measurable.comp
        ((measurable_const.sub (NNReal.continuous_coe.measurable.comp hτm)).prodMk
          (continuous_eval.measurable.comp (measurable_id.prodMk hτm))))
  have he : f =ᵐ[μ] g := hprefix.mono fun p hp =>
    congrArg (fun y => positiveDualWeight κ p (τ p) * y)
      (L.eqOn_value (L.subset_neighborhood (hp _ le_rfl))).symm
  have he' : f ∘ Y =ᵐ[(P : Measure Ω)] g ∘ Y := by
    rw [← hmap] at he
    exact ae_of_ae_map (p := fun p => f p = g p) hY.aemeasurable he
  have hgi : Integrable g μ := by
    rw [show μ = (P : Measure Ω).map Y from hμ.symm]
    exact (integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).mpr (hreal.1.congr he')
  refine ⟨hgi.congr he.symm, ?_⟩
  calc
    (∫ p, f p ∂μ) = ∫ p, g p ∂μ := integral_congr_ae he
    _ = ∫ ω, g (Y ω) ∂(P : Measure Ω) := by
      rw [show μ = (P : Measure Ω).map Y from hμ.symm, integral_map hY.aemeasurable hg.aestronglyMeasurable]
    _ = ∫ ω, f (Y ω) ∂(P : Measure Ω) := integral_congr_ae he'.symm
    _ = U T x.1 := hreal.2

/-- A local forward equation on the open domain of the test implies the genuine
backward expectation on every finite horizon whose reversed space-time trace
stays in that domain. The initial forward time is `T` and the elapsed dual time
is `H`, so the two PDE evaluation times can lie strictly inside its time domain. -/
theorem positiveDualLaw_backward_on_horizon {n : ℕ}
    (θ κ : ℝ) (hκ : 0 ≤ κ) (x : StrictPositiveIncreasing n) (T H : Time) (hHT : H ≤ T)
    {U : ℝ → (Fin n → ℝ) → ℝ} {D : Set (ℝ × (Fin n → ℝ))}
    (hD : IsOpen D) (J : C12JetsOn D U) {C : ℝ}
    (hbound : ∀ t y, (t, y) ∈ D → t ∈ Icc ((T : ℝ) - (H : ℝ)) T → ‖U t y‖ ≤ C)
    (hPDE : ∀ t y, (t, y) ∈ D → t ∈ Icc ((T : ℝ) - (H : ℝ)) T →
      J.time t y = positiveDualRealGenerator θ y (fun i => J.partial i t y)
        (fun i => J.secondPartial i i t y) + positiveDualPotential κ y * U t y)
    (htrace : ∀ᵐ p ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ))),
      ∀ t ≤ H, ((T : ℝ) - (t : ℝ), p t) ∈ D) :
    Integrable (fun p => positiveDualWeight κ p H * U ((T : ℝ) - (H : ℝ)) (p H))
      (positiveDualLaw θ x : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, positiveDualWeight κ p H * U ((T : ℝ) - (H : ℝ)) (p H)
      ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ)))) = U T x.1 := by
  classical
  let μ : Measure (Path (Fin n → ℝ)) := positiveDualLaw θ x
  have hstart : ∀ᵐ p ∂μ, p 0 = x.1 := positiveDualLaw_start θ x
  let z (t : Time) (p : Path (Fin n → ℝ)) : ℝ × (Fin n → ℝ) := ((T : ℝ) - (t : ℝ), p t)
  have hD0 : ((T : ℝ), x.1) ∈ D := by
    obtain ⟨p, hp, hp0⟩ := (htrace.and hstart).exists
    simpa only [NNReal.coe_zero, sub_zero, hp0] using hp 0 bot_le
  let d₀ : D := ⟨((T : ℝ), x.1), hD0⟩
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let E := CompactExhaustion.choice D
  let K (k : ℕ) : Set (ℝ × (Fin n → ℝ)) := Subtype.val '' E (E.find d₀ + k)
  have hKc (k) : IsCompact (K k) := (E.isCompact _).image continuous_subtype_val
  have hKD (k) : K k ⊆ D := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hK0 (k) : ((T : ℝ), x.1) ∈ K k :=
    ⟨d₀, E.subset (Nat.le_add_right _ _) (E.mem_find d₀), rfl⟩
  choose δ hδ hδD using fun k => (hKc k).exists_cthickening_subset_open hD (hKD k)
  let L (k : ℕ) := Metric.cthickening (δ k) (K k) ∩
    (Prod.fst : ℝ × (Fin n → ℝ) → ℝ) ⁻¹' Icc ((T : ℝ) - (H : ℝ)) T
  have hLc (k) : IsCompact (L k) :=
    (hKc k).cthickening.inter_right (isClosed_Icc.preimage continuous_fst)
  have hLD (k) : L k ⊆ D := fun _ h => hδD k h.1
  have htime (t : Time) (ht : t ≤ H) :
      (T : ℝ) - (t : ℝ) ∈ Icc ((T : ℝ) - (H : ℝ)) T :=
    ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr ht) _, sub_le_self _ t.coe_nonneg⟩
  have hzc (p : Path (Fin n → ℝ)) : Continuous (fun t => z t p) :=
    (continuous_const.sub NNReal.continuous_coe).prodMk p.continuous
  have hza (t : Time) : StronglyMeasurable[pathFiltration t] (z t) :=
    stronglyMeasurable_const.prodMk (pathFiltration_measurable_eval t t le_rfl).stronglyMeasurable
  let q (k : ℕ) (t : Time) (p : Path (Fin n → ℝ)) :=
    δ k - Metric.infDist (z t p) (K k)
  have hqc (k) (p : Path (Fin n → ℝ)) : Continuous (fun t => q k t p) :=
    continuous_const.sub ((Metric.continuous_infDist_pt (K k)).comp (hzc p))
  have hqa (k) : StronglyAdapted pathFiltration (q k) := fun t =>
    stronglyMeasurable_const.sub ((Metric.continuous_infDist_pt (K k)).comp_stronglyMeasurable (hza t))
  let τ (k : ℕ) := boundedClosedExitTime (q k) H
  have hτ (k) : IsStoppingTime pathFiltration (fun p => (τ k p : WithTop Time)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous pathFiltration (q k) (hqa k) (hqc k) H
  have hτH (k) (p) : τ k p ≤ H := boundedClosedExitTime_le (q k) H p
  have hprefix (k) : ∀ᵐ p ∂μ, ∀ t ≤ τ k p, z t p ∈ L k := by
    filter_upwards [hstart] with p hp t ht
    have hq0 : 0 ≤ q k 0 p := by
      have hm : z 0 p ∈ K k := by simpa only [z, NNReal.coe_zero, sub_zero, hp] using hK0 k
      simpa only [q, Metric.infDist_zero_of_mem hm, sub_zero] using (hδ k).le
    have hd : Metric.infDist (z t p) (K k) ≤ δ k :=
      sub_nonneg.mp (boundedClosedExitTime_nonneg_through (q k) H p (hqc k p) hq0 t ht)
    refine ⟨Metric.mem_cthickening_iff.mpr ?_, htime t (ht.trans (hτH k p))⟩
    simpa only [Metric.infDist, ENNReal.ofReal_toReal
      (Metric.infEDist_ne_top ⟨_, hK0 k⟩)] using ENNReal.ofReal_le_ofReal hd
  have heventually : ∀ᵐ p ∂μ, ∀ᶠ k in atTop, τ k p = H := by
    filter_upwards [htrace] with p hp
    let A := (fun t => z t p) '' Icc (0 : Time) H
    have hAc : IsCompact A := isCompact_Icc.image (hzc p)
    have hAD : A ⊆ D := by rintro _ ⟨t, ht, rfl⟩; exact hp t ht.2
    have hAs : IsCompact ((Subtype.val : D → _) ⁻¹' A) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
        (by rw [Subtype.range_coe_subtype]; exact hAD)).mpr hAc
    obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hAs
    filter_upwards [eventually_ge_atTop j] with k hk
    refine le_antisymm (hτH k p) (le_of_not_gt fun hn => ?_)
    have ht := boundedClosedExitTime_touch (q k) H p (hqc k p) hn
    have hzk : z (τ k p) p ∈ A := ⟨τ k p, ⟨bot_le, (hτH k p)⟩, rfl⟩
    have hzK : z (τ k p) p ∈ K k := ⟨⟨_, hAD hzk⟩,
      E.subset (hk.trans (Nat.le_add_left _ _)) (hj hzk), rfl⟩
    change δ k - Metric.infDist (z (τ k p) p) (K k) ≤ 0 at ht
    rw [Metric.infDist_zero_of_mem hzK, sub_zero] at ht
    exact (hδ k).not_ge ht
  let f (k : ℕ) (p : Path (Fin n → ℝ)) :=
    positiveDualWeight κ p (τ k p) * U ((T : ℝ) - (τ k p : ℝ)) (p (τ k p))
  let g (p : Path (Fin n → ℝ)) :=
    positiveDualWeight κ p H * U ((T : ℝ) - (H : ℝ)) (p H)
  have hi (k : ℕ) : Integrable (f k) μ ∧ (∫ p, f k p ∂μ) = U T x.1 :=
    positiveDualLaw_stopped_backward θ κ hκ x T hD J (hLc k) (hLD k)
      (fun t y hy => hPDE t y (hLD k hy) hy.2)
      (τ k) (hτ k) (fun p => (hτH k p).trans hHT) (hprefix k)
  have hf (k) : ∀ᵐ p ∂μ, ‖f k p‖ ≤ C := by
    filter_upwards [hprefix k, positiveDualLaw_weight_le_one θ x hκ] with p hp hw
    have ht := hp (τ k p) le_rfl
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (positiveDualWeight_pos κ p (τ k p)).le]
    simpa only [one_mul] using mul_le_mul (hw (τ k p))
      (hbound _ _ (hLD k ht) ht.2) (norm_nonneg _) zero_le_one
  have hg' : ∀ᵐ p ∂μ, ∀ᶠ k in atTop, f k p = g p :=
    heventually.mono fun p hp => hp.mono fun k hk => by simp only [f, g, hk]
  have hpLim : ∀ᵐ p ∂μ, Tendsto (fun k => f k p) atTop (𝓝 (g p)) := by
    filter_upwards [hg'] with p hp
    exact tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm)
  have hlim : Tendsto (fun k => ∫ p, f k p ∂μ) atTop (𝓝 (∫ p, g p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hi k).1.1)
      (integrable_const C) hf hpLim
  have hg : Integrable g μ := by
    have ha : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).1.1) hpLim
    refine (integrable_const C).mono' ha ?_
    filter_upwards [ae_all_iff.mpr hf, hg'] with p hp he
    obtain ⟨k, hk⟩ := he.exists
    rw [← hk]
    exact hp k
  exact ⟨hg, (tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hi k).2.symm)) hlim).symm⟩

/-- The two endpoint expectations require continuity at the endpoints and local
C¹,² jets only for positive forward times strictly below the horizon. -/
theorem positiveDualLaw_backward_to_endpoints {n : ℕ}
    (θ κ : ℝ) (hκ : 0 ≤ κ) (x : StrictPositiveIncreasing n) (T : Time) (hT : 0 < T)
    {U : ℝ → (Fin n → ℝ) → ℝ} {R : Set (Fin n → ℝ)} (hR : IsOpen R)
    (J : C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ R) U)
    (hU : ContinuousOn (uncurry U) (Icc (0 : ℝ) (T : ℝ) ×ˢ R))
    {C : ℝ} (hbound : ∀ t y, t ∈ Ioo (0 : ℝ) (T : ℝ) → y ∈ R → ‖U t y‖ ≤ C)
    (hPDE : ∀ t y, t ∈ Ioo (0 : ℝ) (T : ℝ) → y ∈ R →
      J.time t y = positiveDualRealGenerator θ y (fun i => J.partial i t y)
        (fun i => J.secondPartial i i t y) + positiveDualPotential κ y * U t y)
    (htrace : ∀ᵐ p ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ))), ∀ t ≤ T, p t ∈ R) :
    Integrable (fun p => positiveDualWeight κ p T * U 0 (p T))
      (positiveDualLaw θ x : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, positiveDualWeight κ p T * U 0 (p T)
      ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ)))) = U T x.1 := by
  let μ : Measure (Path (Fin n → ℝ)) := positiveDualLaw θ x
  let r (k : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hr₀ (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr₁ (k : ℕ) : r k < 1 := by
    dsimp only [r]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    have h'' : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h'
    refine h''.congr fun k => ?_
    dsimp only [r]
    field_simp
    ring
  let a (k : ℕ) : Time := ((T : ℝ) * r k).toNNReal
  let b (k : ℕ) : Time := ((T : ℝ) * r k * r k).toNNReal
  have ha (k : ℕ) : (a k : ℝ) = (T : ℝ) * r k :=
    Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg (hr₀ k).le)
  have hb (k : ℕ) : (b k : ℝ) = (T : ℝ) * r k * r k :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg T.coe_nonneg (hr₀ k).le) (hr₀ k).le)
  have hTa (k : ℕ) : (a k : ℝ) < (T : ℝ) := by
    rw [ha]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (hr₁ k) (NNReal.coe_pos.mpr hT)
  have hba (k : ℕ) : (b k : ℝ) < (a k : ℝ) := by
    rw [ha, hb]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (hr₁ k) (mul_pos (NNReal.coe_pos.mpr hT) (hr₀ k))
  have htime (k : ℕ) (t : Time) (ht : t ≤ b k) :
      (a k : ℝ) - (t : ℝ) ∈ Ioo 0 (T : ℝ) :=
    ⟨sub_pos.mpr ((NNReal.coe_le_coe.mpr ht).trans_lt (hba k)),
      (sub_le_self _ t.coe_nonneg).trans_lt (hTa k)⟩
  have haLim : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (T : ℝ)) := by
    simpa only [ha, mul_one] using hr.const_mul (T : ℝ)
  have hbLim : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 (T : ℝ)) := by
    simpa only [ha, hb, mul_one] using haLim.mul hr
  have hbT : Tendsto b atTop (𝓝 T) := by
    simpa only [comp_def, Real.toNNReal_coe] using
      (continuous_real_toNNReal.tendsto (T : ℝ)).comp hbLim
  have hdLim : Tendsto (fun k => (a k : ℝ) - (b k : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self] using haLim.sub hbLim
  have hxR : x.1 ∈ R := by
    obtain ⟨p, hp, hp0⟩ := (htrace.and (positiveDualLaw_start θ x)).exists
    simpa only [hp0] using hp 0 bot_le
  let f (k : ℕ) (p : Path (Fin n → ℝ)) :=
    positiveDualWeight κ p (b k) * U ((a k : ℝ) - (b k : ℝ)) (p (b k))
  let g (p : Path (Fin n → ℝ)) := positiveDualWeight κ p T * U 0 (p T)
  have hi (k : ℕ) : Integrable (f k) μ ∧ ∫ p, f k p ∂μ = U (a k : ℝ) x.1 := by
    apply positiveDualLaw_backward_on_horizon θ κ hκ x (a k) (b k)
      (NNReal.coe_le_coe.mp (hba k).le) (isOpen_Ioo.prod hR) J
    · exact fun t y hy _ => hbound t y hy.1 hy.2
    · exact fun t y hy _ => hPDE t y hy.1 hy.2
    · filter_upwards [htrace] with p hp t ht
      exact ⟨htime k t ht, hp t (ht.trans (NNReal.coe_le_coe.mp ((hba k).trans (hTa k)).le))⟩
  have hf (k : ℕ) : ∀ᵐ p ∂μ, ‖f k p‖ ≤ C := by
    filter_upwards [htrace, positiveDualLaw_weight_le_one θ x hκ] with p hp hw
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (positiveDualWeight_pos κ p (b k)).le]
    simpa only [one_mul] using mul_le_mul (hw (b k))
      (hbound _ _ (htime k (b k) le_rfl) (hp _ (NNReal.coe_le_coe.mp ((hba k).trans (hTa k)).le)))
      (norm_nonneg _) zero_le_one
  have hgLim : ∀ᵐ p ∂μ, Tendsto (fun k => f k p) atTop (𝓝 (g p)) := by
    filter_upwards [htrace] with p hp
    have hcont : Continuous (fun t => positiveDualWeight κ p t) :=
      (continuous_positiveDualWeight κ).comp (continuous_const.prodMk continuous_id)
    have hw := (hcont.tendsto T).comp hbT
    have hmem : ((0 : ℝ), p T) ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ R :=
      ⟨⟨le_rfl, T.coe_nonneg⟩, hp T le_rfl⟩
    have hz := hdLim.prodMk_nhds ((p.continuous.tendsto T).comp hbT)
    have hz' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := Icc (0 : ℝ) (T : ℝ) ×ˢ R) _ hz <| Eventually.of_forall fun k =>
        ⟨Ioo_subset_Icc_self (htime k (b k) le_rfl),
          hp _ (NNReal.coe_le_coe.mp ((hba k).trans (hTa k)).le)⟩
    have hUc : Tendsto (uncurry U) (𝓝[Icc (0 : ℝ) (T : ℝ) ×ˢ R] (0, p T))
        (𝓝 (U 0 (p T))) := hU _ hmem
    exact hw.mul (hUc.comp hz')
  have hs : Tendsto (fun k => U (a k : ℝ) x.1) atTop (𝓝 (U (T : ℝ) x.1)) := by
    have hmem : ((T : ℝ), x.1) ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ R :=
      ⟨⟨T.coe_nonneg, le_rfl⟩, hxR⟩
    have hz := haLim.prodMk_nhds (tendsto_const_nhds (x := x.1))
    have hz' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := Icc (0 : ℝ) (T : ℝ) ×ˢ R) _ hz <| Eventually.of_forall fun k =>
        ⟨⟨(a k).coe_nonneg, (hTa k).le⟩, hxR⟩
    have hUc : Tendsto (uncurry U) (𝓝[Icc (0 : ℝ) (T : ℝ) ×ˢ R] ((T : ℝ), x.1))
        (𝓝 (U T x.1)) := hU _ hmem
    exact hUc.comp hz'
  have hlim : Tendsto (fun k => ∫ p, f k p ∂μ) atTop (𝓝 (∫ p, g p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hi k).1.1)
      (integrable_const C) hf hgLim
  have hg : Integrable g μ := by
    have ha' : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).1.1) hgLim
    refine (integrable_const C).mono' ha' ?_
    filter_upwards [ae_all_iff.mpr hf, hgLim] with p hb' hlim'
    exact le_of_tendsto' hlim'.norm hb'
  exact ⟨hg, tendsto_nhds_unique hlim (hs.congr fun k => (hi k).2.symm)⟩

/-- At zero elapsed time the weight is one and the dual is at its deterministic start. -/
theorem positiveDualLaw_backward_zero {n : ℕ} (θ κ : ℝ) (x : StrictPositiveIncreasing n)
    (U : ℝ → (Fin n → ℝ) → ℝ) :
    Integrable (fun p => positiveDualWeight κ p 0 * U 0 (p 0))
      (positiveDualLaw θ x : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, positiveDualWeight κ p 0 * U 0 (p 0)
      ∂(positiveDualLaw θ x : Measure (Path (Fin n → ℝ)))) = U 0 x.1 := by
  have h : (fun p => positiveDualWeight κ p 0 * U 0 (p 0))
      =ᵐ[(positiveDualLaw θ x : Measure (Path (Fin n → ℝ)))] (fun _ => U 0 x.1) :=
    (positiveDualLaw_start θ x).mono fun p hp => by simp only [positiveDualWeight_zero, one_mul, hp]
  exact ⟨(integrable_const _).congr h.symm, (integral_congr_ae h).trans (by simp)⟩

end LaguerrePolyaEvolutions
