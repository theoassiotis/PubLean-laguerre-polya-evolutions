module

public import LaguerrePolyaEvolutions.SignedDual
public import InterlacingDiffusions.Analysis.C12Cutoff
import GLNSpde.Entire.GLResidual
import GLNSpde.Finite.ParticleIto
import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
import InterlacingDiffusions.Stochastic.TimeDependentItoC12Canonical
import LaguerreEvolution.Internal.JacobiClosedGapExit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
import MatrixBougerol.ContinuousFiniteDriverItoProduct
import MatrixBougerol.DeterministicExponentialIto

/-! The backward Itô calculation for the signed finite dual of Assiotis–Li
(arXiv:2611.08073v1, after (49)). The signed path law is supplied by its exact
Brownian SDE and sign-chamber specification. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology
open GLNSpde GLNSpde.Draft
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto

namespace LaguerrePolyaEvolutions

@[simp] theorem signedDualWeight_zero {n : ℕ} (b : ℝ) (p : Path (Fin n → ℝ)) :
    signedDualWeight b p 0 = 1 := by simp [signedDualWeight, timeIntegral]

set_option backward.isDefEq.respectTransparency false in
/-- The complex variable weight has the exact finite-variation derivative
prescribed by the Hua–Pickrell potential. -/
theorem signedDualWeight_sub_one_eq_integral {n : ℕ} (b : ℝ)
    (p : Path (Fin n → ℝ)) (t : Time) :
    signedDualWeight b p t - 1 =
      ∫ r in Ioc (0 : ℝ) (t : ℝ),
        signedDualWeight b p r.toNNReal * signedDualPotential b (p r.toNNReal) := by
  let f : ℝ → ℂ := fun r => signedDualPotential b (p r.toNNReal)
  let g : ℝ → ℂ := fun r => ∫ u in (0 : ℝ)..r, f u
  let v : ℝ → ℂ := fun r => Complex.exp (g r)
  have hf : Continuous f :=
    (continuous_signedDualPotential b).comp (p.continuous.comp continuous_real_toNNReal)
  have hg (r : ℝ) : HasDerivAt g (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hv (r : ℝ) : HasDerivAt v (v r * f r) r := by
    have h := ((Complex.hasDerivAt_exp (g r)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r (hg r)
    change HasDerivAt v (f r * v r) r at h
    rwa [mul_comm] at h
  have he (r : ℝ) (hr : 0 ≤ r) : v r = signedDualWeight b p r.toNNReal := by
    simp only [v, g, signedDualWeight, timeIntegral, Real.coe_toNNReal r hr, f]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hv r) ((continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt).mul hf
      |>.intervalIntegrable (0 : ℝ) (t : ℝ))
  rw [intervalIntegral.integral_of_le t.coe_nonneg, he _ t.coe_nonneg, he 0 le_rfl] at hI
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, signedDualWeight_zero] at hI
  rw [← hI]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrArg (fun z => z * f r) (he r hr.1.le)

/-- Each real-linear projection of the signed weight is a finite-variation
factor with the projected complex derivative. -/
theorem signedDualWeight_projection_sub_eq_integral {n : ℕ} (b : ℝ)
    (p : Path (Fin n → ℝ)) (t : Time) (L : ℂ →L[ℝ] ℝ) :
    L (signedDualWeight b p t) - L 1 =
      ∫ r in Ioc (0 : ℝ) (t : ℝ),
        L (signedDualWeight b p r.toNNReal * signedDualPotential b (p r.toNNReal)) := by
  have hW : Continuous (fun q : Time => signedDualWeight b p q) :=
    Complex.continuous_exp.comp ((continuous_path_timeIntegral (continuous_signedDualPotential b)).comp
      (continuous_const.prodMk continuous_id))
  have hC : Continuous (fun r : ℝ =>
      signedDualWeight b p r.toNNReal * signedDualPotential b (p r.toNNReal)) :=
    (hW.comp continuous_real_toNNReal).mul
      ((continuous_signedDualPotential b).comp (p.continuous.comp continuous_real_toNNReal))
  have hI : IntegrableOn
      (fun r : ℝ => signedDualWeight b p r.toNNReal * signedDualPotential b (p r.toNNReal))
      (Ioc (0 : ℝ) (t : ℝ)) volume :=
    hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [L.integral_comp_comm hI, ← signedDualWeight_sub_one_eq_integral b p t, map_sub]

/-- Time reversal of the signed forward equation cancels the drift at the
exact complex weight, including its imaginary part. -/
theorem signedDual_backward_drift_zero {n : ℕ} (a b : ℝ) (x : Fin n → ℝ)
    (value time weight : ℂ) (first second : Fin n → ℂ)
    (hPDE : time = signedDualGenerator a x first second + signedDualPotential b x * value) :
    weight * (-time + signedDualGenerator a x first second) +
      value * (weight * signedDualPotential b x) = 0 := by
  rw [hPDE]
  ring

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

section Realisation

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

private def signedDualTestDrift {V : ℝ → (Fin n → ℝ) → ℝ}
    (a : ℝ) (J : C12Jets V) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  J.time t x + ∑ i, (x i ^ 2 * J.secondPartial i i t x + signedDualDrift a x i * J.partial i t x)

private theorem signedDualTestDrift_intervalIntegrable
    {V : ℝ → (Fin n → ℝ) → ℝ} (a : ℝ) (J : C12Jets V)
    (p : Path (Fin n → ℝ))
    (hb : ∀ i s t, IntervalIntegrable (fun r : ℝ => signedDualDrift a (p r.toNNReal) i) volume s t)
    (s t : ℝ) :
    IntervalIntegrable (fun r : ℝ => signedDualTestDrift a J r.toNNReal (p r.toNNReal))
      volume s t := by
  have hc : Continuous (fun r : ℝ => ((r.toNNReal : ℝ), p r.toNNReal)) :=
    (NNReal.continuous_coe.prodMk p.continuous).comp continuous_real_toNNReal
  apply ((J.continuous_time.comp hc).intervalIntegrable s t).add
  have hi (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
      p r.toNNReal i ^ 2 * J.secondPartial i i r.toNNReal (p r.toNNReal) +
        signedDualDrift a (p r.toNNReal) i * J.partial i r.toNNReal (p r.toNNReal)) volume s t := by
    have hx := ((continuous_apply i).comp p.continuous).comp continuous_real_toNNReal
    exact ((hx.pow 2).mul ((J.continuous_secondPartial i i).comp hc)
      |>.intervalIntegrable s t).add
      ((hb i s t).mul_continuousOn ((J.continuous_partial i).comp hc).continuousOn)
  convert IntervalIntegrable.sum Finset.univ (fun i _ => hi i) using 1
  ext r
  simp only [Finset.sum_apply]

private theorem integral_signedDualTestDrift
    {V : ℝ → (Fin n → ℝ) → ℝ} (a : ℝ) (J : C12Jets V)
    (p : Path (Fin n → ℝ)) (T : Time)
    (hb : ∀ i s t, IntervalIntegrable (fun r : ℝ => signedDualDrift a (p r.toNNReal) i) volume s t) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), signedDualTestDrift a J r.toNNReal (p r.toNNReal)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), J.time r.toNNReal (p r.toNNReal)) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        J.partial i r.toNNReal (p r.toNNReal) * signedDualDrift a (p r.toNNReal) i) +
      (1 / 2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        J.secondPartial i i r.toNNReal (p r.toNNReal) * (signedDualDiffusion (p r.toNNReal) i) ^ 2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let D : ℝ → ℝ := fun r => J.time r.toNNReal (p r.toNNReal)
  let A : Fin n → ℝ → ℝ := fun i r => J.partial i r.toNNReal (p r.toNNReal) * signedDualDrift a (p r.toNNReal) i
  let Q : Fin n → ℝ → ℝ := fun i r => J.secondPartial i i r.toNNReal (p r.toNNReal) * (signedDualDiffusion (p r.toNNReal) i) ^ 2
  have hc : Continuous (fun r : ℝ => ((r.toNNReal : ℝ), p r.toNNReal)) :=
    (NNReal.continuous_coe.prodMk p.continuous).comp continuous_real_toNNReal
  have hD : Integrable D μ :=
    ((J.continuous_time.comp hc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA (i) : Integrable (A i) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hb i 0 T).continuousOn_mul ((J.continuous_partial i).comp hc).continuousOn)
  have hQ (i) : Integrable (Q i) μ := by
    have hx : Continuous (fun r : ℝ => signedDualDiffusion (p r.toNNReal) i) :=
      (continuous_const.mul ((continuous_apply i).comp p.continuous)).comp continuous_real_toNNReal
    exact ((((J.continuous_secondPartial i i).comp hc).mul (hx.pow 2)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have heq (r : ℝ) :
      signedDualTestDrift a J r.toNNReal (p r.toNNReal) =
        D r + (∑ i, A i r) + (1 / 2 : ℝ) * ∑ i, Q i r := by
    rw [signedDualTestDrift, Finset.sum_add_distrib, Finset.mul_sum]
    dsimp only [Q, A, D]
    rw [add_assoc, add_comm (∑ i, J.partial i _ _ * _)]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hs := signedDualDiffusion_sq_half (p r.toNNReal) i
      rw [← hs]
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
private theorem signedDual_c12_residual (a : ℝ) (Y : Ω → Path (Fin n → ℝ))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t)) (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t, IntervalIntegrable (fun r : ℝ =>
      signedDualDrift a (Y ω r.toNNReal) i) volume 0 (t : ℝ))
    (hdyadic : ∀ i (t : Time), TendstoInMeasure P
      (fun k => itoSum (fun r ω => signedDualDiffusion (Y ω r) i) (fun r ω => B i ω r) t k) atTop
      (fun ω => Y ω t i - Y ω 0 i - timeIntegral (fun r => signedDualDrift a (Y ω r) i) t))
    {V : ℝ → (Fin n → ℝ) → ℝ} (J : C12Jets V)
    (hV : HasCompactSupport (uncurry V)) :
    ∃ L : Fin n → Process Ω ℝ, ∃ (hLa : ∀ i, StronglyAdapted F (L i))
      (hLc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => L i t ω)),
      L = (fun i (t : Time) ω => J.partial i t (Y ω t) * signedDualDiffusion (Y ω t) i) ∧
      ∀ᵐ ω ∂P, ∀ T : Time,
        V T (Y ω T) - V 0 (Y ω 0) -
            (∫ r in Ioc (0 : ℝ) (T : ℝ), signedDualTestDrift a J r.toNNReal (Y ω r.toNNReal)) =
          ∑ i, driverIto hB i (L i) (hLa i) (hLc i) T ω := by
  let X : Process Ω (Fin n → ℝ) := fun t ω => Y ω t
  let d : Process Ω (Fin n → ℝ) := fun t ω i => signedDualDrift a (Y ω t) i
  let K : Process Ω (Fin n → ℝ) := fun t ω i => signedDualDiffusion (Y ω t) i
  let Z : Fin n → Ω → StieltjesFunction Time := fun _ _ => 0
  have hXa : StronglyAdapted F X := fun t => (hYa t).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := Eventually.of_forall fun ω => (Y ω).continuous
  have hKa (i : Fin n) : StronglyAdapted F (fun t ω => K t ω i) := fun t =>
    stronglyMeasurable_const.mul ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hKc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    hXc.mono fun _ h => continuous_const.mul ((continuous_apply i).comp h)
  have hb : ∀ᵐ ω ∂P, ∀ i s t, IntervalIntegrable (fun r : ℝ => d r.toNNReal ω i) volume s t :=
    hint.mono fun ω hω i s t => (hω i s).symm.trans (hω i t)
  have hXI (i : Fin n) (t : Time) := dyadicItoSum_ae_eq_continuousLocalIto
    (hB.2.2.1 i) F (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun r ω => K r ω i) (hKa i) (hKc i) t (hdyadic i t)
  obtain ⟨C, hC, h₁, h₂⟩ := J.bounded_partials_of_hasCompactSupport hV
  have hIto := timeDependent_ito_C12_finiteVariation_continuous
    (fun i t ω => B i ω t) hB.2.2.1 F (isBrownianFamily_stronglyAdapted hB)
    (isBrownianFamily_increment_indep hB)
    (fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    X d K hXa hXc (fun i => hb.mono fun ω hω => hω i) hKa hKc
    Z Z (fun _ => Eventually.of_forall fun _ => continuous_const)
    (fun _ => Eventually.of_forall fun _ => continuous_const)
    (fun i t => by
      simpa only [Z, sub_self, sub_zero, X, d, timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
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
  refine ⟨c12NoiseWeight J X K, c12NoiseWeight_adapted F J X K hXa hKa,
    c12NoiseWeight_continuous P J X K hXc hKc, rfl, ?_⟩
  filter_upwards [hIto, hb] with ω hω hbω T
  have hFormula := hω T
  have hGen := integral_signedDualTestDrift a J (Y ω) T (hbω)
  simp only [Z, sub_self, Finset.sum_const_zero, add_zero, c12TimeIntegral, c12TimeWeight,
    c12LinearWeight, c12QuadraticWeight] at hFormula
  change V T (Y ω T) - V 0 (Y ω 0) = _ + _ + _ + _ at hFormula
  rw [hGen]
  exact sub_eq_iff_eq_add.mpr (by
    change V T (Y ω T) - V 0 (Y ω 0) = _ + _
    simpa only [driverIto, c12CanonicalIto, X, d, K, add_assoc] using hFormula)

private def signedDualWeightDerivative (b : ℝ) (p : Path (Fin n → ℝ)) (t : Time) : ℂ :=
  signedDualWeight b p t * signedDualPotential b (p t)

private def signedWeightedTestDrift {V : ℝ → (Fin n → ℝ) → ℝ}
    (a b : ℝ) (J : C12Jets V) (Λ : ℂ →L[ℝ] ℝ) (p : Path (Fin n → ℝ)) (t : Time) : ℝ :=
  Λ (signedDualWeight b p t) * signedDualTestDrift a J t (p t) +
    V t (p t) * Λ (signedDualWeightDerivative b p t)

set_option backward.isDefEq.respectTransparency false in
private theorem signedWeightedTest_stopped_representation
    (a b : ℝ) (Y : Ω → Path (Fin n → ℝ))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t)) (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t, IntervalIntegrable (fun r : ℝ =>
      signedDualDrift a (Y ω r.toNNReal) i) volume 0 (t : ℝ))
    (hdyadic : ∀ i (t : Time), TendstoInMeasure P
      (fun k => itoSum (fun r ω => signedDualDiffusion (Y ω r) i) (fun r ω => B i ω r) t k) atTop
      (fun ω => Y ω t i - Y ω 0 i - timeIntegral (fun r => signedDualDrift a (Y ω r) i) t))
    {V : ℝ → (Fin n → ℝ) → ℝ} (J : C12Jets V)
    (hV : HasCompactSupport (uncurry V)) (Λ : ℂ →L[ℝ] ℝ)
    (T : Time) (ρ : Ω → Time) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop Time)))
    (hρT : ∀ ω, ρ ω ≤ T) {K : Set (ℝ × (Fin n → ℝ))} (hK : IsCompact K)
    (hprefix : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ((T : ℝ) - (t : ℝ), Y ω t) ∈ K) :
    ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P,
        Λ (signedDualWeight b (Y ω) (ρ ω)) * V (ρ ω) (Y ω (ρ ω)) -
            Λ 1 * V 0 (Y ω 0) =
          (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), signedWeightedTestDrift a b J Λ (Y ω) r.toNNReal)
            + M ω := by
  let E : Process Ω ℝ := fun t ω => Λ (signedDualWeight b (Y ω) t)
  let S : Process Ω ℝ := fun t ω => V t (Y ω t)
  let A : Process Ω ℝ := fun t ω => Λ (signedDualWeightDerivative b (Y ω) t)
  let D : Process Ω ℝ := fun t ω => signedDualTestDrift a J t (Y ω t)
  let O : Process Ω ℝ := fun _ _ => 0
  have hEa : StronglyAdapted F E := fun t => by
    have hW : Measurable[pathFiltration t] (fun p : Path (Fin n → ℝ) => signedDualWeight b p t) :=
      Complex.continuous_exp.measurable.comp
        (pathFiltration_measurable_timeIntegral (continuous_signedDualPotential b) t)
    exact ((Λ.continuous.measurable.comp hW).comp
      (measurable_iff_comap_le.mpr (pathFiltration_comap_le F Y hYa t))).stronglyMeasurable
  have hWc (ω : Ω) : Continuous (fun t : Time => signedDualWeight b (Y ω) t) :=
    Complex.continuous_exp.comp ((continuous_path_timeIntegral (continuous_signedDualPotential b)).comp
      (continuous_const.prodMk continuous_id))
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) := Eventually.of_forall fun ω =>
    Λ.continuous.comp (hWc ω)
  have hSa : StronglyAdapted F S := fun t => J.continuous_value.comp_stronglyMeasurable
    (stronglyMeasurable_const.prodMk (hYa t).stronglyMeasurable)
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) := Eventually.of_forall fun ω =>
    J.continuous_value.comp (NNReal.continuous_coe.prodMk (Y ω).continuous)
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => A r.toNNReal ω) volume s t :=
    Eventually.of_forall fun ω s t =>
      ((Λ.continuous.comp ((hWc ω).mul ((continuous_signedDualPotential b).comp (Y ω).continuous))).comp
        continuous_real_toNNReal).intervalIntegrable s t
  have hd : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t :=
    hint.mono fun ω hω =>
      signedDualTestDrift_intervalIntegrable a J (Y ω) (fun i s t => (hω i s).symm.trans (hω i t))
  have hOa : StronglyAdapted F O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := Eventually.of_forall fun _ => continuous_const
  obtain ⟨H, hHa, hHc, hH, hS⟩ := signedDual_c12_residual a Y hYa hB hint hdyadic J hV
  let Ba := isBrownianFamily_stronglyAdapted hB
  let hind := isBrownianFamily_increment_indep hB
  have hOz (i : Fin n) := continuousLocalIto_of_zero (hB.2.2.1 i) F (Ba i) (hind i)
    O hOa hOc (fun _ _ => rfl)
  have hEI (u : Time) :
      (fun ω => E u ω - E 0 ω - ∫ r in Ioc (0 : ℝ) (u : ℝ), A r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j O hOa hOc u ω := by
    filter_upwards [ae_all_iff.mpr hOz] with ω hz
    change Λ (signedDualWeight b (Y ω) u) - Λ (signedDualWeight b (Y ω) 0) -
      (∫ r in Ioc (0 : ℝ) (u : ℝ), A r.toNNReal ω) = _
    rw [signedDualWeight_zero, signedDualWeight_projection_sub_eq_integral b (Y ω) u Λ]
    change (∫ r in Ioc (0 : ℝ) (u : ℝ), A r.toNNReal ω) - _ = _
    simp only [sub_self, driverIto, hz, Finset.sum_const_zero]
  have hSI (u : Time) :
      (fun ω => S u ω - S 0 ω - ∫ r in Ioc (0 : ℝ) (u : ℝ), D r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j (H j) (hHa j) (hHc j) u ω :=
    hS.mono fun ω hw => hw u
  have hp := MatrixBougerol.ContinuousFiniteDriverItoProduct.continuous_finite_driver_product_ito
    (fun j t ω => B j ω t) hB.2.2.1 F Ba hind
    (fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    E S A D hEa hSa hEc hSc ha hd
    (fun _ => O) H (fun _ => hOa) hHa (fun _ => hOc) hHc hEI hSI
  have hno (i : Fin n) := continuousLocalIto_of_zero (hB.2.2.1 i) F (Ba i) (hind i)
    (fun t ω => S t ω * O t ω) (fun t => (hSa t).mul (hOa t))
    ((hSc.and hOc).mono fun _ h => h.1.mul h.2) (fun _ _ => mul_zero _)
  let I (i : Fin n) := weightedLocalIto (hB.2.2.1 i) F (Ba i) (hind i)
    E (H i) hEa (hHa i) hEc (hHc i)
  obtain ⟨C, hC, hC₁, _⟩ := J.bounded_partials_of_hasCompactSupport hV
  have hmean (i : Fin n) :
      Integrable (fun ω => I i (ρ ω) ω) P ∧ (∫ ω, I i (ρ ω) ω ∂P) = 0 := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (((continuous_apply i).comp continuous_snd).continuousOn :
        ContinuousOn (fun z : ℝ × (Fin n → ℝ) => z.2 i) K)
    let N : ℝ≥0 := ⟨‖Λ‖ * (C * (‖Real.sqrt 2‖ * max M 0)), by positivity⟩
    apply continuousLocalIto_bounded_stopping_mean (hB.2.2.1 i) F (Ba i) (hind i)
      (fun t ω => E t ω * H i t ω) (fun t => (hEa t).mul (hHa i t))
      ((hEc.and (hHc i)).mono fun _ h => h.1.mul h.2) ρ hρ T hρT N
    filter_upwards [hprefix] with ω hk t ht
    have hw : ‖E t ω‖ ≤ ‖Λ‖ := by
      change ‖Λ (signedDualWeight b (Y ω) t)‖ ≤ ‖Λ‖
      calc
        _ ≤ ‖Λ‖ * ‖signedDualWeight b (Y ω) t‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left (norm_signedDualWeight_le_one b (Y ω) t) (norm_nonneg _)
        _ = _ := mul_one _
    have hH1 : ‖H i t ω‖ ≤ C * (‖Real.sqrt 2‖ * max M 0) := by
      rw [hH, norm_mul, signedDualDiffusion, norm_mul]
      apply mul_le_mul
      · rw [Real.norm_eq_abs]
        exact hC₁ i t (Y ω t)
      · exact mul_le_mul_of_nonneg_left ((hM _ (hk t ht)).trans (le_max_left _ _)) (norm_nonneg _)
      · positivity
      · exact hC
    rw [norm_mul]
    exact mul_le_mul hw hH1 (norm_nonneg _) (norm_nonneg _)
  refine ⟨fun ω => ∑ i, I i (ρ ω) ω, integrable_finsetSum Finset.univ (fun i _ => (hmean i).1),
    ?_, ?_⟩
  · rw [integral_finsetSum Finset.univ (fun i _ => (hmean i).1)]
    exact Finset.sum_eq_zero (fun i _ => (hmean i).2)
  · filter_upwards [hp, ae_all_iff.mpr hno] with ω hω hz
    have hz' : (∑ j, weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j)
      S O hSa hOa hSc hOc (ρ ω) ω) = 0 := Finset.sum_eq_zero fun j _ => hz j (ρ ω)
    have h := hω (ρ ω)
    change E (ρ ω) ω * S (ρ ω) ω - E 0 ω * S 0 ω =
      (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), E r.toNNReal ω * D r.toNNReal ω +
        S r.toNNReal ω * A r.toNNReal ω + ∑ j, O r.toNNReal ω * H j r.toNNReal ω) +
      (∑ i, I i (ρ ω) ω) + _ at h
    simp only [O, zero_mul, Finset.sum_const_zero, add_zero, hz'] at h
    simpa only [E, S, A, D, signedDualWeight_zero, signedWeightedTestDrift, NNReal.coe_zero] using h

private theorem signedDualTestDrift_reverse_eq
    {V : ℝ → (Fin n → ℝ) → ℝ} {D K : Set (ℝ × (Fin n → ℝ))}
    {J : C12JetsOn D V} (L : C12CompactExtension J K) (a T t : ℝ) (x : Fin n → ℝ)
    (hx : (T - t, x) ∈ K) :
    signedDualTestDrift a (reverseC12Jets L.jets T) t x =
      -J.time (T - t) x + ∑ i, (x i ^ 2 * J.secondPartial i i (T - t) x +
        signedDualDrift a x i * J.partial i (T - t) x) := by
  have h := L.subset_neighborhood hx
  change -L.jets.time (T - t) x + ∑ i, (x i ^ 2 *
    L.jets.hessian (T - t) x (Pi.single i 1) (Pi.single i 1) +
      signedDualDrift a x i * L.jets.space (T - t) x (Pi.single i 1)) = _
  rw [show L.jets.time (T - t) x = J.time (T - t) x from L.eqOn_time h,
    show L.jets.hessian (T - t) x = J.hessian (T - t) x from L.eqOn_hessian h,
    show L.jets.space (T - t) x = J.space (T - t) x from L.eqOn_space h]
  rfl

private theorem hasCompactSupport_uncurry_reverse {V : ℝ → (Fin n → ℝ) → ℝ}
    (T : ℝ) (hV : HasCompactSupport (uncurry V)) :
    HasCompactSupport (uncurry (fun t x => V (T - t) x)) := by
  let e : (ℝ × (Fin n → ℝ)) ≃ₜ (ℝ × (Fin n → ℝ)) :=
    (Homeomorph.subLeft T).prodCongr (Homeomorph.refl _)
  exact hV.comp_homeomorph e

set_option backward.isDefEq.respectTransparency false in
private theorem signedDual_stopped_backward_on_realisation
    (a b : ℝ) (Y : Ω → Path (Fin n → ℝ))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t)) (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t, IntervalIntegrable (fun r : ℝ =>
      signedDualDrift a (Y ω r.toNNReal) i) volume 0 (t : ℝ))
    (hdyadic : ∀ i (t : Time), TendstoInMeasure P
      (fun k => itoSum (fun r ω => signedDualDiffusion (Y ω r) i) (fun r ω => B i ω r) t k) atTop
      (fun ω => Y ω t i - Y ω 0 i - timeIntegral (fun r => signedDualDrift a (Y ω r) i) t))
    (T : Time) (x : Fin n → ℝ) (hstart : ∀ᵐ ω ∂P, Y ω 0 = x)
    {U : ℝ → (Fin n → ℝ) → ℂ} {D K : Set (ℝ × (Fin n → ℝ))}
    (Jr : C12JetsOn D (fun t y => (U t y).re))
    (Ji : C12JetsOn D (fun t y => (U t y).im))
    (Lr : C12CompactExtension Jr K) (Li : C12CompactExtension Ji K) (hK : IsCompact K)
    (hPDE : ∀ t y, (t, y) ∈ K →
      (⟨Jr.time t y, Ji.time t y⟩ : ℂ) =
        signedDualGenerator a y
          (fun i => ⟨Jr.partial i t y, Ji.partial i t y⟩)
          (fun i => ⟨Jr.secondPartial i i t y, Ji.secondPartial i i t y⟩) +
          signedDualPotential b y * U t y)
    (ρ : Ω → Time) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop Time)))
    (hρT : ∀ ω, ρ ω ≤ T)
    (hprefix : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ((T : ℝ) - (t : ℝ), Y ω t) ∈ K) :
    Integrable (fun ω => signedDualWeight b (Y ω) (ρ ω) *
      U ((T : ℝ) - (ρ ω : ℝ)) (Y ω (ρ ω))) P ∧
    (∫ ω, signedDualWeight b (Y ω) (ρ ω) *
      U ((T : ℝ) - (ρ ω : ℝ)) (Y ω (ρ ω)) ∂P) = U T x := by
  let Vr (t : ℝ) (y : Fin n → ℝ) := Lr.value ((T : ℝ) - t) y
  let Vi (t : ℝ) (y : Fin n → ℝ) := Li.value ((T : ℝ) - t) y
  let Br : C12Jets Vr := reverseC12Jets Lr.jets T
  let Bi : C12Jets Vi := reverseC12Jets Li.jets T
  have hVr := hasCompactSupport_uncurry_reverse (T : ℝ) Lr.hasCompactSupport_value
  have hVi := hasCompactSupport_uncurry_reverse (T : ℝ) Li.hasCompactSupport_value
  obtain ⟨Mrr, hMrr, hMrr₀, hrr⟩ := signedWeightedTest_stopped_representation a b Y hYa hB
    hint hdyadic Br hVr Complex.reCLM T ρ hρ hρT hK hprefix
  obtain ⟨Mii, hMii, hMii₀, hii⟩ := signedWeightedTest_stopped_representation a b Y hYa hB
    hint hdyadic Bi hVi Complex.imCLM T ρ hρ hρT hK hprefix
  obtain ⟨Mri, hMri, hMri₀, hri⟩ := signedWeightedTest_stopped_representation a b Y hYa hB
    hint hdyadic Bi hVi Complex.reCLM T ρ hρ hρT hK hprefix
  obtain ⟨Mir, hMir, hMir₀, hir⟩ := signedWeightedTest_stopped_representation a b Y hYa hB
    hint hdyadic Br hVr Complex.imCLM T ρ hρ hρT hK hprefix
  have hvalue (p : Path (Fin n → ℝ)) (t : Time) (ht : ((T : ℝ) - (t : ℝ), p t) ∈ K) :
      Vr t (p t) = (U ((T : ℝ) - (t : ℝ)) (p t)).re ∧
      Vi t (p t) = (U ((T : ℝ) - (t : ℝ)) (p t)).im :=
    ⟨Lr.eqOn_value (Lr.subset_neighborhood ht), Li.eqOn_value (Li.subset_neighborhood ht)⟩
  have hcancel (p : Path (Fin n → ℝ)) (t : Time) (ht : ((T : ℝ) - (t : ℝ), p t) ∈ K) :
      signedWeightedTestDrift a b Br Complex.reCLM p t =
        signedWeightedTestDrift a b Bi Complex.imCLM p t ∧
      signedWeightedTestDrift a b Bi Complex.reCLM p t =
        -signedWeightedTestDrift a b Br Complex.imCLM p t := by
    let q := (T : ℝ) - (t : ℝ)
    let y := p t
    let w := signedDualWeight b p t
    let d := signedDualWeightDerivative b p t
    have hEq := hPDE q y ht
    have hd : (⟨signedDualTestDrift a Br t y, signedDualTestDrift a Bi t y⟩ : ℂ) =
        -(signedDualPotential b y * U q y) := by
      apply Complex.ext
      · have hh := congrArg Complex.re hEq
        simp only [signedDualGenerator, Complex.add_re, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
        change Jr.time q y = _ at hh
        change signedDualTestDrift a Br t y = -(signedDualPotential b y * U q y).re
        rw [show signedDualTestDrift a Br t y =
          -Jr.time q y + ∑ i, (y i ^ 2 * Jr.secondPartial i i q y +
            signedDualDrift a y i * Jr.partial i q y) from
            signedDualTestDrift_reverse_eq Lr a T t y ht, Complex.mul_re]
        linarith only [hh]
      · have hh := congrArg Complex.im hEq
        simp only [signedDualGenerator, Complex.add_im, Complex.im_sum, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hh
        change Ji.time q y = _ at hh
        change signedDualTestDrift a Bi t y = -(signedDualPotential b y * U q y).im
        rw [show signedDualTestDrift a Bi t y =
          -Ji.time q y + ∑ i, (y i ^ 2 * Ji.secondPartial i i q y +
            signedDualDrift a y i * Ji.partial i q y) from
            signedDualTestDrift_reverse_eq Li a T t y ht, Complex.mul_im]
        linarith only [hh]
    have hv : (⟨Vr t y, Vi t y⟩ : ℂ) = U q y :=
      Complex.ext (hvalue p t ht).1 (hvalue p t ht).2
    have hz : w * (⟨signedDualTestDrift a Br t y, signedDualTestDrift a Bi t y⟩ : ℂ) +
        (⟨Vr t y, Vi t y⟩ : ℂ) * d = 0 := by
      rw [hd, hv]
      change w * -(signedDualPotential b y * U q y) + U q y * (w * signedDualPotential b y) = 0
      ring
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.mul_re, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.zero_im] at him
    change w.re * signedDualTestDrift a Br t y - w.im * signedDualTestDrift a Bi t y +
      (Vr t y * d.re - Vi t y * d.im) = 0 at hre
    change w.re * signedDualTestDrift a Bi t y + w.im * signedDualTestDrift a Br t y +
      (Vr t y * d.im + Vi t y * d.re) = 0 at him
    unfold signedWeightedTestDrift
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    exact ⟨by linarith only [hre], by linarith only [him]⟩
  let f (ω : Ω) := signedDualWeight b (Y ω) (ρ ω) * U ((T : ℝ) - (ρ ω : ℝ)) (Y ω (ρ ω))
  have hparts : ∀ᵐ ω ∂P, (f ω).re = (U T x).re + (Mrr ω - Mii ω) ∧
      (f ω).im = (U T x).im + (Mri ω + Mir ω) := by
    filter_upwards [hrr, hii, hri, hir, hprefix, hstart] with ω hrrω hiiω hriω hirω hk h0
    have hR : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        signedWeightedTestDrift a b Br Complex.reCLM (Y ω) r.toNNReal) =
        ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), signedWeightedTestDrift a b Bi Complex.imCLM (Y ω) r.toNNReal := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact (hcancel (Y ω) r.toNNReal (hk _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).1
    have hI : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        signedWeightedTestDrift a b Bi Complex.reCLM (Y ω) r.toNNReal) =
        -(∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), signedWeightedTestDrift a b Br Complex.imCLM (Y ω) r.toNNReal) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact (hcancel (Y ω) r.toNNReal (hk _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2
    have h0r := (hvalue (Y ω) 0 (hk 0 bot_le)).1
    have h0i := (hvalue (Y ω) 0 (hk 0 bot_le)).2
    simp only [NNReal.coe_zero, sub_zero, h0] at h0r h0i
    have hTr := (hvalue (Y ω) (ρ ω) (hk (ρ ω) le_rfl)).1
    have hTi := (hvalue (Y ω) (ρ ω) (hk (ρ ω) le_rfl)).2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
      one_mul, zero_mul, sub_zero, hTr, hTi, h0, h0r, h0i] at hrrω hiiω hriω hirω
    dsimp only [f]
    rw [Complex.mul_re, Complex.mul_im]
    exact ⟨by linarith only [hrrω, hiiω, hR], by linarith only [hriω, hirω, hI]⟩
  let Rf (ω : Ω) := (U T x).re + (Mrr ω - Mii ω)
  let If (ω : Ω) := (U T x).im + (Mri ω + Mir ω)
  have hRi : Integrable Rf P := (integrable_const _).add (hMrr.sub hMii)
  have hIi : Integrable If P := (integrable_const _).add (hMri.add hMir)
  have heq : f =ᵐ[P] (fun ω => (Rf ω : ℂ) + Complex.I * (If ω : ℂ)) := by
    filter_upwards [hparts] with ω hω
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using hω.1
    · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, zero_mul, one_mul, zero_add] using hω.2
  have hRm : (∫ ω, Rf ω ∂P) = (U T x).re := by
    have hsub : Integrable (fun ω => Mrr ω - Mii ω) P := hMrr.sub hMii
    have h := integral_add (integrable_const ((U T x).re)) hsub
    change (∫ ω, Rf ω ∂P) = (∫ _ : Ω, (U T x).re ∂P) + (∫ ω, Mrr ω - Mii ω ∂P) at h
    rw [h, integral_sub hMrr hMii, hMrr₀, hMii₀, sub_self, add_zero,
      integral_const, probReal_univ, one_smul]
  have hIm : (∫ ω, If ω ∂P) = (U T x).im := by
    have hadd : Integrable (fun ω => Mri ω + Mir ω) P := hMri.add hMir
    have h := integral_add (integrable_const ((U T x).im)) hadd
    change (∫ ω, If ω ∂P) = (∫ _ : Ω, (U T x).im ∂P) + (∫ ω, Mri ω + Mir ω ∂P) at h
    rw [h, integral_add hMri hMir, hMri₀, hMir₀, add_zero, add_zero,
      integral_const, probReal_univ, one_smul]
  have hfi : Integrable f P := (hRi.ofReal.add (hIi.ofReal.const_mul Complex.I)).congr heq.symm
  refine ⟨hfi, Complex.ext ?_ ?_⟩
  · have h : (∫ ω, f ω ∂P).re = ∫ ω, (f ω).re ∂P :=
      (Complex.reCLM.integral_comp_comm hfi).symm
    exact h.trans ((integral_congr_ae (hparts.mono fun _ h => h.1)).trans hRm)
  · have h : (∫ ω, f ω ∂P).im = ∫ ω, (f ω).im ∂P :=
      (Complex.imCLM.integral_comp_comm hfi).symm
    exact h.trans ((integral_congr_ae (hparts.mono fun _ h => h.2)).trans hIm)

end Realisation

set_option maxHeartbeats 800000 in
/-- Weighted backward Itô on a compact stopped prefix of a supplied signed dual
with the exact finite Brownian equation of Lemma 3.2. The two real jets describe
one complex test and (49) is imposed on the compact region used by the stop. -/
theorem SignedDualLawSpec.stopped_backward {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {x : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ x μ)
    (b : ℝ) (T : Time) {U : ℝ → (Fin n → ℝ) → ℂ} {D K : Set (ℝ × (Fin n → ℝ))}
    (hD : IsOpen D) (Jr : C12JetsOn D (fun t y => (U t y).re))
    (Ji : C12JetsOn D (fun t y => (U t y).im)) (hK : IsCompact K) (hKD : K ⊆ D)
    (hPDE : ∀ t y, (t, y) ∈ K →
      (⟨Jr.time t y, Ji.time t y⟩ : ℂ) =
        signedDualGenerator a y
          (fun i => ⟨Jr.partial i t y, Ji.partial i t y⟩)
          (fun i => ⟨Jr.secondPartial i i t y, Ji.secondPartial i i t y⟩) +
          signedDualPotential b y * U t y)
    (τ : Path (Fin n → ℝ) → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (hτT : ∀ p, τ p ≤ T)
    (hprefix : ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
      ∀ t ≤ τ p, ((T : ℝ) - (t : ℝ), p t) ∈ K) :
    Integrable (fun p => signedDualWeight b p (τ p) * U ((T : ℝ) - (τ p : ℝ)) (p (τ p)))
      (μ : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, signedDualWeight b p (τ p) * U ((T : ℝ) - (τ p : ℝ)) (p (τ p))
      ∂(μ : Measure (Path (Fin n → ℝ)))) = U T x := by
  obtain ⟨Lr⟩ := Jr.exists_extension hD hK hKD
  obtain ⟨Li⟩ := Ji.exists_extension hD hK hKD
  obtain ⟨Ω, m, P, F, Y, B, hY, hmap, hYa, _, hB, hint, hdyadic⟩ := hμ.equation
  let : MeasurableSpace Ω := m
  have hYa' (t : Time) : Measurable[F t] (fun ω => Y ω t) := by
    rw [BorelSpace.measurable_eq (α := Fin n → ℝ)]
    exact hYa t
  let ρ := τ ∘ Y
  have hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop Time)) := by
    intro t
    exact pathFiltration_comap_le F Y hYa' t _ ⟨_, hτ t, rfl⟩
  have hstart : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = x := by
    have hp : ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))), p 0 = x := hμ.start
    rw [← hmap] at hp
    exact ae_of_ae_map hY.aemeasurable hp
  have hpre : ∀ᵐ ω ∂(P : Measure Ω), ∀ t ≤ ρ ω, ((T : ℝ) - (t : ℝ), Y ω t) ∈ K :=
    ae_of_ae_map hY.aemeasurable (hmap.symm ▸ hprefix)
  have hreal := signedDual_stopped_backward_on_realisation a b Y hYa' hB hint hdyadic T
    x hstart Jr Ji Lr Li hK hPDE ρ hρ (fun ω => hτT (Y ω)) hpre
  have hτm : Measurable τ := by
    have hc : Measurable (fun p => (τ p : WithTop Time)) :=
      (hτ.measurable_of_le (fun p => WithTop.coe_le_coe.mpr (hτT p))).mono (pathFiltration.le T) le_rfl
    simpa only [Function.comp_def, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe] using WithTop.measurable_untopA.comp hc
  let f (p : Path (Fin n → ℝ)) :=
    signedDualWeight b p (τ p) * U ((T : ℝ) - (τ p : ℝ)) (p (τ p))
  let g (p : Path (Fin n → ℝ)) :=
    signedDualWeight b p (τ p) *
      ((Lr.value ((T : ℝ) - (τ p : ℝ)) (p (τ p)) : ℂ) +
        Complex.I * (Li.value ((T : ℝ) - (τ p : ℝ)) (p (τ p)) : ℂ))
  have hw : Measurable (fun p : Path (Fin n → ℝ) => signedDualWeight b p (τ p)) := by
    let primitive (q : Path (Fin n → ℝ) × Time) :=
      timeIntegral (fun r => signedDualPotential b (q.1 r)) q.2
    have hPrimitive : Measurable primitive :=
      (continuous_path_timeIntegral (continuous_signedDualPotential b)).measurable
    have hPair : Measurable (fun p : Path (Fin n → ℝ) => (p, τ p)) :=
      measurable_id.prodMk hτm
    change Measurable (Complex.exp ∘ primitive ∘ (fun p : Path (Fin n → ℝ) => (p, τ p)))
    exact Complex.continuous_exp.measurable.comp (hPrimitive.comp hPair)
  have ht : Measurable (fun p : Path (Fin n → ℝ) => ((T : ℝ) - (τ p : ℝ), p (τ p))) :=
    (measurable_const.sub (NNReal.continuous_coe.measurable.comp hτm)).prodMk
      (continuous_eval.measurable.comp (measurable_id.prodMk hτm))
  have hg : Measurable g := hw.mul <|
    (Complex.continuous_ofReal.measurable.comp (Lr.jets.continuous_value.measurable.comp ht)).add
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (Li.jets.continuous_value.measurable.comp ht)))
  have he : f =ᵐ[(μ : Measure (Path (Fin n → ℝ)))] g := by
    filter_upwards [hprefix] with p hp
    have hr := Lr.eqOn_value (Lr.subset_neighborhood (hp _ le_rfl))
    have hi := Li.eqOn_value (Li.subset_neighborhood (hp _ le_rfl))
    change Lr.value ((T : ℝ) - (τ p : ℝ)) (p (τ p)) =
      (U ((T : ℝ) - (τ p : ℝ)) (p (τ p))).re at hr
    change Li.value ((T : ℝ) - (τ p : ℝ)) (p (τ p)) =
      (U ((T : ℝ) - (τ p : ℝ)) (p (τ p))).im at hi
    dsimp only [f, g]
    rw [hr, hi]
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have he' : f ∘ Y =ᵐ[(P : Measure Ω)] g ∘ Y := by
    rw [← hmap] at he
    exact ae_of_ae_map (p := fun p => f p = g p) hY.aemeasurable he
  have hgi : Integrable g (μ : Measure (Path (Fin n → ℝ))) := by
    rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).mpr (hreal.1.congr he')
  refine ⟨hgi.congr he.symm, ?_⟩
  calc
    (∫ p, f p ∂(μ : Measure (Path (Fin n → ℝ)))) = ∫ p, g p ∂(μ : Measure (Path (Fin n → ℝ))) :=
      integral_congr_ae he
    _ = ∫ ω, g (Y ω) ∂(P : Measure Ω) := by
      rw [← hmap, integral_map hY.aemeasurable hg.aestronglyMeasurable]
    _ = ∫ ω, f (Y ω) ∂(P : Measure Ω) := integral_congr_ae he'.symm
    _ = U T x := hreal.2

/-- Exhaustion by compact stopped prefixes gives the backward expectation on any
finite elapsed horizon whose reversed trace stays in the open jet domain. -/
theorem SignedDualLawSpec.backward_on_horizon {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {x : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ x μ)
    (b : ℝ) (T H : Time) (hHT : H ≤ T)
    {U : ℝ → (Fin n → ℝ) → ℂ} {D : Set (ℝ × (Fin n → ℝ))}
    (hD : IsOpen D) (Jr : C12JetsOn D (fun t y => (U t y).re))
    (Ji : C12JetsOn D (fun t y => (U t y).im)) {C : ℝ}
    (hbound : ∀ t y, (t, y) ∈ D → t ∈ Icc ((T : ℝ) - (H : ℝ)) T → ‖U t y‖ ≤ C)
    (hPDE : ∀ t y, (t, y) ∈ D → t ∈ Icc ((T : ℝ) - (H : ℝ)) T →
      (⟨Jr.time t y, Ji.time t y⟩ : ℂ) =
        signedDualGenerator a y
          (fun i => ⟨Jr.partial i t y, Ji.partial i t y⟩)
          (fun i => ⟨Jr.secondPartial i i t y, Ji.secondPartial i i t y⟩) +
          signedDualPotential b y * U t y)
    (htrace : ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
      ∀ t ≤ H, ((T : ℝ) - (t : ℝ), p t) ∈ D) :
    Integrable (fun p => signedDualWeight b p H * U ((T : ℝ) - (H : ℝ)) (p H))
      (μ : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, signedDualWeight b p H * U ((T : ℝ) - (H : ℝ)) (p H)
      ∂(μ : Measure (Path (Fin n → ℝ)))) = U T x := by
  classical
  let ν : Measure (Path (Fin n → ℝ)) := μ
  have hstart : ∀ᵐ p ∂ν, p 0 = x := hμ.start
  let z (t : Time) (p : Path (Fin n → ℝ)) : ℝ × (Fin n → ℝ) := ((T : ℝ) - (t : ℝ), p t)
  have hD0 : ((T : ℝ), x) ∈ D := by
    obtain ⟨p, hp, hp0⟩ := (htrace.and hstart).exists
    simpa only [NNReal.coe_zero, sub_zero, hp0] using hp 0 bot_le
  let d₀ : D := ⟨((T : ℝ), x), hD0⟩
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let E := CompactExhaustion.choice D
  let K (k : ℕ) : Set (ℝ × (Fin n → ℝ)) := Subtype.val '' E (E.find d₀ + k)
  have hKc (k) : IsCompact (K k) := (E.isCompact _).image continuous_subtype_val
  have hKD (k) : K k ⊆ D := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hK0 (k) : ((T : ℝ), x) ∈ K k :=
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
  have hprefix (k) : ∀ᵐ p ∂ν, ∀ t ≤ τ k p, z t p ∈ L k := by
    filter_upwards [hstart] with p hp t ht
    have hq0 : 0 ≤ q k 0 p := by
      have hm : z 0 p ∈ K k := by simpa only [z, NNReal.coe_zero, sub_zero, hp] using hK0 k
      simpa only [q, Metric.infDist_zero_of_mem hm, sub_zero] using (hδ k).le
    have hd : Metric.infDist (z t p) (K k) ≤ δ k :=
      sub_nonneg.mp (boundedClosedExitTime_nonneg_through (q k) H p (hqc k p) hq0 t ht)
    refine ⟨Metric.mem_cthickening_iff.mpr ?_, htime t (ht.trans (hτH k p))⟩
    simpa only [Metric.infDist, ENNReal.ofReal_toReal
      (Metric.infEDist_ne_top ⟨_, hK0 k⟩)] using ENNReal.ofReal_le_ofReal hd
  have heventually : ∀ᵐ p ∂ν, ∀ᶠ k in atTop, τ k p = H := by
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
    signedDualWeight b p (τ k p) * U ((T : ℝ) - (τ k p : ℝ)) (p (τ k p))
  let g (p : Path (Fin n → ℝ)) :=
    signedDualWeight b p H * U ((T : ℝ) - (H : ℝ)) (p H)
  have hi (k : ℕ) : Integrable (f k) ν ∧ (∫ p, f k p ∂ν) = U T x :=
    hμ.stopped_backward b T hD Jr Ji (hLc k) (hLD k)
      (fun t y hy => hPDE t y (hLD k hy) hy.2)
      (τ k) (hτ k) (fun p => (hτH k p).trans hHT) (hprefix k)
  have hf (k) : ∀ᵐ p ∂ν, ‖f k p‖ ≤ C := by
    filter_upwards [hprefix k] with p hp
    have ht := hp (τ k p) le_rfl
    dsimp only [f]
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (norm_signedDualWeight_le_one b p (τ k p))
      (hbound _ _ (hLD k ht) ht.2) (norm_nonneg _) zero_le_one
  have hg' : ∀ᵐ p ∂ν, ∀ᶠ k in atTop, f k p = g p :=
    heventually.mono fun p hp => hp.mono fun k hk => by simp only [f, g, hk]
  have hpLim : ∀ᵐ p ∂ν, Tendsto (fun k => f k p) atTop (𝓝 (g p)) := by
    filter_upwards [hg'] with p hp
    exact tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm)
  have hlim : Tendsto (fun k => ∫ p, f k p ∂ν) atTop (𝓝 (∫ p, g p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hi k).1.1)
      (integrable_const C) hf hpLim
  have hg : Integrable g ν := by
    have ha : AEStronglyMeasurable g ν :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).1.1) hpLim
    refine (integrable_const C).mono' ha ?_
    filter_upwards [ae_all_iff.mpr hf, hg'] with p hp he
    obtain ⟨k, hk⟩ := he.exists
    rw [← hk]
    exact hp k
  exact ⟨hg, (tendsto_nhds_unique (tendsto_const_nhds.congr (fun k => (hi k).2.symm)) hlim).symm⟩

/-- Endpoint continuity and interior C¹,² jets suffice for the weighted
backward identity of a supplied signed dual on its open chamber. -/
theorem SignedDualLawSpec.backward_to_endpoints {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {x : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ x μ)
    (b : ℝ) (T : Time) (hT : 0 < T)
    {U : ℝ → (Fin n → ℝ) → ℂ} {R : Set (Fin n → ℝ)} (hR : IsOpen R)
    (Jr : C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ R) (fun t y => (U t y).re))
    (Ji : C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ R) (fun t y => (U t y).im))
    (hU : ContinuousOn (uncurry U) (Icc (0 : ℝ) (T : ℝ) ×ˢ R))
    {C : ℝ} (hbound : ∀ t y, t ∈ Ioo (0 : ℝ) (T : ℝ) → y ∈ R → ‖U t y‖ ≤ C)
    (hPDE : ∀ t y, t ∈ Ioo (0 : ℝ) (T : ℝ) → y ∈ R →
      (⟨Jr.time t y, Ji.time t y⟩ : ℂ) =
        signedDualGenerator a y
          (fun i => ⟨Jr.partial i t y, Ji.partial i t y⟩)
          (fun i => ⟨Jr.secondPartial i i t y, Ji.secondPartial i i t y⟩) +
          signedDualPotential b y * U t y)
    (htrace : ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))), ∀ t ≤ T, p t ∈ R) :
    Integrable (fun p => signedDualWeight b p T * U 0 (p T))
      (μ : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, signedDualWeight b p T * U 0 (p T)
      ∂(μ : Measure (Path (Fin n → ℝ)))) = U T x := by
  let ν : Measure (Path (Fin n → ℝ)) := μ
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
  let α (k : ℕ) : Time := ((T : ℝ) * r k).toNNReal
  let β (k : ℕ) : Time := ((T : ℝ) * r k * r k).toNNReal
  have ha (k : ℕ) : (α k : ℝ) = (T : ℝ) * r k :=
    Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg (hr₀ k).le)
  have hb (k : ℕ) : (β k : ℝ) = (T : ℝ) * r k * r k :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg T.coe_nonneg (hr₀ k).le) (hr₀ k).le)
  have hTa (k : ℕ) : (α k : ℝ) < (T : ℝ) := by
    rw [ha]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (hr₁ k) (NNReal.coe_pos.mpr hT)
  have hba (k : ℕ) : (β k : ℝ) < (α k : ℝ) := by
    rw [ha, hb]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (hr₁ k) (mul_pos (NNReal.coe_pos.mpr hT) (hr₀ k))
  have htime (k : ℕ) (t : Time) (ht : t ≤ β k) :
      (α k : ℝ) - (t : ℝ) ∈ Ioo 0 (T : ℝ) :=
    ⟨sub_pos.mpr ((NNReal.coe_le_coe.mpr ht).trans_lt (hba k)),
      (sub_le_self _ t.coe_nonneg).trans_lt (hTa k)⟩
  have haLim : Tendsto (fun k => (α k : ℝ)) atTop (𝓝 (T : ℝ)) := by
    simpa only [ha, mul_one] using hr.const_mul (T : ℝ)
  have hbLim : Tendsto (fun k => (β k : ℝ)) atTop (𝓝 (T : ℝ)) := by
    simpa only [ha, hb, mul_one] using haLim.mul hr
  have hbT : Tendsto β atTop (𝓝 T) := by
    simpa only [comp_def, Real.toNNReal_coe] using
      (continuous_real_toNNReal.tendsto (T : ℝ)).comp hbLim
  have hdLim : Tendsto (fun k => (α k : ℝ) - (β k : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self] using haLim.sub hbLim
  have hxR : x ∈ R := by
    obtain ⟨p, hp, hp0⟩ := (htrace.and hμ.start).exists
    simpa only [hp0] using hp 0 bot_le
  let f (k : ℕ) (p : Path (Fin n → ℝ)) :=
    signedDualWeight b p (β k) * U ((α k : ℝ) - (β k : ℝ)) (p (β k))
  let g (p : Path (Fin n → ℝ)) := signedDualWeight b p T * U 0 (p T)
  have hi (k : ℕ) : Integrable (f k) ν ∧ ∫ p, f k p ∂ν = U (α k : ℝ) x := by
    apply hμ.backward_on_horizon b (α k) (β k)
      (NNReal.coe_le_coe.mp (hba k).le) (isOpen_Ioo.prod hR) Jr Ji
    · exact fun t y hy _ => hbound t y hy.1 hy.2
    · exact fun t y hy _ => hPDE t y hy.1 hy.2
    · filter_upwards [htrace] with p hp t ht
      exact ⟨htime k t ht, hp t (ht.trans (NNReal.coe_le_coe.mp ((hba k).trans (hTa k)).le))⟩
  have hf (k : ℕ) : ∀ᵐ p ∂ν, ‖f k p‖ ≤ C := by
    filter_upwards [htrace] with p hp
    dsimp only [f]
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (norm_signedDualWeight_le_one b p (β k))
      (hbound _ _ (htime k (β k) le_rfl) (hp _ (NNReal.coe_le_coe.mp ((hba k).trans (hTa k)).le)))
      (norm_nonneg _) zero_le_one
  have hgLim : ∀ᵐ p ∂ν, Tendsto (fun k => f k p) atTop (𝓝 (g p)) := by
    filter_upwards [htrace] with p hp
    have hcont : Continuous (fun t => signedDualWeight b p t) :=
      (Complex.continuous_exp.comp (continuous_path_timeIntegral (continuous_signedDualPotential b))).comp
        (continuous_const.prodMk continuous_id)
    have hw := (hcont.tendsto T).comp hbT
    have hmem : ((0 : ℝ), p T) ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ R :=
      ⟨⟨le_rfl, T.coe_nonneg⟩, hp T le_rfl⟩
    have hz := hdLim.prodMk_nhds ((p.continuous.tendsto T).comp hbT)
    have hz' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := Icc (0 : ℝ) (T : ℝ) ×ˢ R) _ hz <| Eventually.of_forall fun k =>
        ⟨Ioo_subset_Icc_self (htime k (β k) le_rfl),
          hp _ (NNReal.coe_le_coe.mp ((hba k).trans (hTa k)).le)⟩
    have hUc : Tendsto (uncurry U) (𝓝[Icc (0 : ℝ) (T : ℝ) ×ˢ R] (0, p T))
        (𝓝 (U 0 (p T))) := hU _ hmem
    exact hw.mul (hUc.comp hz')
  have hs : Tendsto (fun k => U (α k : ℝ) x) atTop (𝓝 (U (T : ℝ) x)) := by
    have hmem : ((T : ℝ), x) ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ R :=
      ⟨⟨T.coe_nonneg, le_rfl⟩, hxR⟩
    have hz := haLim.prodMk_nhds (tendsto_const_nhds (x := x))
    have hz' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := Icc (0 : ℝ) (T : ℝ) ×ˢ R) _ hz <| Eventually.of_forall fun k =>
        ⟨⟨(α k).coe_nonneg, (hTa k).le⟩, hxR⟩
    have hUc : Tendsto (uncurry U) (𝓝[Icc (0 : ℝ) (T : ℝ) ×ˢ R] ((T : ℝ), x))
        (𝓝 (U T x)) := hU _ hmem
    exact hUc.comp hz'
  have hlim : Tendsto (fun k => ∫ p, f k p ∂ν) atTop (𝓝 (∫ p, g p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hi k).1.1)
      (integrable_const C) hf hgLim
  have hg : Integrable g ν := by
    have ha' : AEStronglyMeasurable g ν :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).1.1) hgLim
    refine (integrable_const C).mono' ha' ?_
    filter_upwards [ae_all_iff.mpr hf, hgLim] with p hb' hlim'
    exact le_of_tendsto' hlim'.norm hb'
  exact ⟨hg, tendsto_nhds_unique hlim (hs.congr fun k => (hi k).2.symm)⟩

/-- At time zero the signed dual is at its deterministic start and its complex
weight is one. -/
theorem SignedDualLawSpec.backward_zero {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {x : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ x μ)
    (b : ℝ) (U : ℝ → (Fin n → ℝ) → ℂ) :
    Integrable (fun p => signedDualWeight b p 0 * U 0 (p 0))
      (μ : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, signedDualWeight b p 0 * U 0 (p 0)
      ∂(μ : Measure (Path (Fin n → ℝ)))) = U 0 x := by
  have h : (fun p => signedDualWeight b p 0 * U 0 (p 0))
      =ᵐ[(μ : Measure (Path (Fin n → ℝ)))] (fun _ => U 0 x) :=
    hμ.start.mono fun p hp => by simp only [signedDualWeight_zero, one_mul, hp]
  exact ⟨(integrable_const _).congr h.symm, (integral_congr_ae h).trans (by simp)⟩

/-- Signed backward duality on the law's specified chamber, including zero
elapsed time. The all-time trace property is supplied by the signed law. -/
theorem SignedDualLawSpec.backward_on_chamber {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {x : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ x μ)
    (b : ℝ) (T : Time) {U : ℝ → (Fin n → ℝ) → ℂ}
    (Jr : C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ)
      (fun t y => (U t y).re))
    (Ji : C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ)
      (fun t y => (U t y).im))
    (hU : ContinuousOn (uncurry U) (Icc (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ))
    {C : ℝ} (hbound : ∀ t y, t ∈ Ioo (0 : ℝ) (T : ℝ) → y ∈ signedDualChamber ℓ → ‖U t y‖ ≤ C)
    (hPDE : ∀ t y, t ∈ Ioo (0 : ℝ) (T : ℝ) → y ∈ signedDualChamber ℓ →
      (⟨Jr.time t y, Ji.time t y⟩ : ℂ) =
        signedDualGenerator a y
          (fun i => ⟨Jr.partial i t y, Ji.partial i t y⟩)
          (fun i => ⟨Jr.secondPartial i i t y, Ji.secondPartial i i t y⟩) +
          signedDualPotential b y * U t y) :
    Integrable (fun p => signedDualWeight b p T * U 0 (p T))
      (μ : Measure (Path (Fin n → ℝ))) ∧
    (∫ p, signedDualWeight b p T * U 0 (p T)
      ∂(μ : Measure (Path (Fin n → ℝ)))) = U T x := by
  obtain rfl | hT := eq_or_lt_of_le (show 0 ≤ T from bot_le)
  · exact hμ.backward_zero b U
  · exact hμ.backward_to_endpoints b T hT (isOpen_signedDualChamber ℓ) Jr Ji hU hbound hPDE
      (hμ.chamber.mono fun _ hp t _ => hp t)

end LaguerrePolyaEvolutions
