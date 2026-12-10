module

public import MatrixBougerol.ScalarRotationIto
public import MatrixBougerol.ScalarRotationScale
public import MatrixBougerol.FiniteLinearItoAssembly

/-!
True real and imaginary spectral exponential martingales for an actual
finite-driver stochastic integral with constant coefficient Gram sum.
All finite-horizon predictable L² classes are produced in the proof.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.ScalarRotationIto MatrixBougerol.ScalarRotationScale
open MatrixBougerol.DeterministicExponentialIto MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.ScalarRotationExponential

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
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
  (U : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
  (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
  (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
  (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (C : α → ℝ≥0)
  (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
  (hUI : ∀ T, (fun ω => U T ω - U 0 ω) =ᵐ[P] fun ω => ∑ j,
    continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
  (hU0 : U 0 =ᵐ[P] fun _ => (0 : ℝ)) (q : ℝ) (hq : 0 ≤ q)
  (hGram : ∀ᵐ ω ∂P, ∀ t, ∑ j, K j t ω ^ 2 = q)

include hUa hUc hKa hKc C hKb hUI hU0 hcross hjoint hq hGram in
set_option backward.isDefEq.respectTransparency false in
/-- Bounded harmonic functions yield true exponential martingales. The proof
uses the actual C² Itô formula, full product rule, and finite-energy producer. -/
theorem harmonic_exponential_martingale (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (-g x) x)
    (D E : ℝ≥0) (hd : ∀ x, ‖dg x‖ ≤ (D : ℝ)) (he : ∀ x, ‖g x‖ ≤ (E : ℝ)) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (q / 2 * (t : ℝ)) * g (U t ω)) ℱ P ∧
      (fun ω => Real.exp (q / 2 * ((0 : ℝ≥0) : ℝ)) * g (U 0 ω)) =ᵐ[P] fun _ => g 0 := by
  obtain ⟨hLa, hLc, hformula⟩ := scalar_ito_C2 B hB ℱ hBa hind hcross hjoint
    U hUa hUc K hKa hKc C hKb hUI g dg (fun x => -g x) hgc hg hdg D E hd
    (fun x => by simpa only [norm_neg] using he x)
  let X : ℝ≥0 → Ω → ℝ := fun t ω => g (U t ω)
  let L : α → ℝ≥0 → Ω → ℝ := fun j t ω => dg (U t ω) * K j t ω
  have hXa : StronglyAdapted ℱ X := fun t => hgc.continuous.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hUc.mono fun _ hc => hgc.continuous.comp hc
  have hXI S : (fun ω => X S ω - X 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), -(q / 2) * X u.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j) S ω := by
    filter_upwards [hformula, hGram] with ω hf hgr
    have h := hf S
    have heq : (fun r : ℝ => -g (U r.toNNReal ω) *
        ∑ j, K j r.toNNReal ω * K j r.toNNReal ω) = fun r => -q * g (U r.toNNReal ω) := by
      funext r
      have hg' := hgr r.toNNReal
      simp only [pow_two] at hg'
      rw [hg']
      ring
    rw [heq, integral_const_mul] at h
    dsimp only [X, L]
    rw [integral_const_mul]
    linarith only [h]
  have hscaled := expScale_cancelDrift_sde B hB ℱ hBa hind hcross hjoint
    (q / 2) X hXa hXc L hLa hLc hXI
  have hLb j : ∀ᵐ ω ∂P, ∀ t, ‖L j t ω‖ ≤ ((D * C j : ℝ≥0) : ℝ) := by
    filter_upwards [hKb j] with ω hk
    intro t
    simpa only [L, norm_mul, NNReal.coe_mul] using
      mul_le_mul (hd _) (hk t) (norm_nonneg _) D.coe_nonneg
  let J := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (expScale (q / 2) (L j))
    (expScale_adapted ℱ (q / 2) (L j) (hLa j)) (expScale_continuous (q / 2) (L j) (hLc j))
  have hJ j : Martingale (J j) ℱ P := continuousLocalIto_martingale_of_memLp
    (hB j) ℱ (hBa j) (hind j) _ _ _ (fun T => expScale_horizon_memLp ℱ (q / 2)
      (by positivity) (L j) (hLa j) (hLc j) (D * C j) (hLb j) T)
  have hsum := finite_linear_martingale ℱ (fun _ => (1 : ℝ)) J hJ
  have hm := (martingale_const ℱ P (g 0)).add hsum
  refine ⟨hm.congr (expScale_adapted ℱ (q / 2) X hXa) (fun T => ?_), ?_⟩
  · filter_upwards [hscaled, hU0] with ω hs hz
    have h := hs T
    simp only [expScale, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, X, hz] at h
    simpa only [Pi.add_apply, finiteLinearProcess, one_mul, J] using
      (show g 0 + ∑ j, J j T ω = Real.exp (q / 2 * (T : ℝ)) * g (U T ω) by linarith only [h])
  · filter_upwards [hU0] with ω hz
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, hz]

include hUa hUc hKa hKc C hKb hUI hU0 hcross hjoint hq hGram in
set_option backward.isDefEq.respectTransparency false in
/-- The real and imaginary spectral exponential processes are true
martingales on all nonnegative times, and start almost surely at one and zero. -/
theorem cos_sin_exponential_martingales :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (q / 2 * (t : ℝ)) * Real.cos (U t ω)) ℱ P ∧
    Martingale (fun (t : ℝ≥0) ω => Real.exp (q / 2 * (t : ℝ)) * Real.sin (U t ω)) ℱ P ∧
    (fun ω => Real.exp (q / 2 * ((0 : ℝ≥0) : ℝ)) * Real.cos (U 0 ω)) =ᵐ[P] (fun _ => 1) ∧
    (fun ω => Real.exp (q / 2 * ((0 : ℝ≥0) : ℝ)) * Real.sin (U 0 ω)) =ᵐ[P] (fun _ => 0) := by
  have hc := harmonic_exponential_martingale B hB ℱ hBa hind hcross hjoint U hUa hUc
    K hKa hKc C hKb hUI hU0 q hq hGram Real.cos (fun x => -Real.sin x) (by fun_prop)
    Real.hasDerivAt_cos (fun x => (Real.hasDerivAt_sin x).neg) 1 1
    (fun x => by simpa only [norm_neg, Real.norm_eq_abs, NNReal.coe_one] using Real.abs_sin_le_one x)
    (fun x => by simpa only [Real.norm_eq_abs, NNReal.coe_one] using Real.abs_cos_le_one x)
  have hs := harmonic_exponential_martingale B hB ℱ hBa hind hcross hjoint U hUa hUc
    K hKa hKc C hKb hUI hU0 q hq hGram Real.sin Real.cos (by fun_prop)
    Real.hasDerivAt_sin Real.hasDerivAt_cos 1 1
    (fun x => by simpa only [Real.norm_eq_abs, NNReal.coe_one] using Real.abs_cos_le_one x)
    (fun x => by simpa only [Real.norm_eq_abs, NNReal.coe_one] using Real.abs_sin_le_one x)
  exact ⟨hc.1, hs.1, by simpa only [Real.cos_zero] using hc.2, by simpa only [Real.sin_zero] using hs.2⟩

end MatrixBougerol.ScalarRotationExponential
