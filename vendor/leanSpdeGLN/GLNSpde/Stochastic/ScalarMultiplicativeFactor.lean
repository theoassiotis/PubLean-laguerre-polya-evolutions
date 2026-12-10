module

public import GLNSpde.Finite.LogSDEExponentiationScalar
import MatrixBougerol.CanonicalItoDriverNeg
import MatrixBougerol.MultiplicativeAdjointDynamics

/-! The integrating factor for one real Brownian multiplicative noise. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoDriverNeg
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.MultiplicativeAdjointDynamics

namespace GLNSpde
open Draft

variable {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Process Ω ℝ}

set_option maxHeartbeats 800000 in
/-- An adapted scalar solution with Brownian coefficient equal to its state
has an absolutely continuous path after multiplication by the inverse
geometric Brownian factor. On one event this identity holds for all times. -/
theorem multiplicativeBrownian_integratingFactor
    (hB : IsBrownianReal B P) (F : Filtration Time m) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (X a : Process Ω ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hXI : ∀ T, (fun ω => X T ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        continuousLocalIto hB F hBa hind X hXa hXc T) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      X T ω * Real.exp (-B T ω + (T : ℝ) / 2) - X 0 ω * Real.exp (-B 0 ω) =
        timeIntegral (fun r => Real.exp (-B r ω + (r : ℝ) / 2) * a r ω) T := by
  let U : Process Ω ℝ := fun t ω => -B t ω + (t : ℝ) / 2
  let Y : Process Ω ℝ := fun t ω => Real.exp (U t ω)
  have hUa : StronglyAdapted F U :=
    fun t => (hBa t).fun_neg.add stronglyMeasurable_const
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
    hB.cont.mono fun _ h => h.neg.add (NNReal.continuous_coe.div_const _)
  have hYa : StronglyAdapted F Y := fun t => Real.continuous_exp.comp_stronglyMeasurable (hUa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
    hUc.mono fun _ h => Real.continuous_exp.comp h
  let H : Process Ω ℝ := fun t ω => -(Y t ω)
  have hHa : StronglyAdapted F H := fun t => (hYa t).fun_neg
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := hYc.mono fun _ h => h.neg
  have hU (T : Time) : (fun ω => U T ω - U 0 ω -
      ∫ _r in Ioc (0 : ℝ) (T : ℝ), (1 / 2 : ℝ)) =ᵐ[P]
        fun ω => negDriver B T ω - negDriver B 0 ω := by
    apply ae_of_all
    intro ω
    rw [← intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_const]
    simp only [U, negDriver, NNReal.coe_zero, smul_eq_mul, sub_zero, zero_div, add_zero]
    ring
  have hYJ (T : Time) : (fun ω => Y T ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), Y r.toNNReal ω) =ᵐ[P]
        continuousLocalIto hB F hBa hind H hHa hHc T := by
    have he := exp_of_additiveBrownian_residual (B := negDriver B) (U := U)
      (a := fun _ _ => 1 / 2) (negDriver_isBrownian hB) F (negDriver_adapted F B hBa)
      (negDriver_increment_indep F B hind) hUa hUc
      (ae_of_all _ fun _ _ _ => intervalIntegrable_const) hU T
    have hn := continuousLocalIto_neg_driver_fixed hB F hBa hind Y hYa hYc T
    have hm := continuousLocalIto_const_mul hB F hBa hind (-1) Y hYa hYc
    have hf : (fun t ω => (-1 : ℝ) * Y t ω) = H := by
      funext t ω
      exact neg_one_mul _
    filter_upwards [he, hn, hm] with ω heω hnω hmω
    change Y T ω - Y 0 ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), Y r.toNNReal ω) = _
    simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one] at heω
    rw [heω, hnω]
    simpa only [hf, neg_one_mul] using (hmω T).symm
  have hYi : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => Y r.toNNReal ω) volume s t :=
    hYc.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have hp := continuous_finite_driver_product_ito
    (fun _ : Unit => B) (fun _ => hB) F (fun _ => hBa) (fun _ => hind)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    X Y a Y hXa hYa hXc hYc ha hYi (fun _ => X) (fun _ => H)
    (fun _ => hXa) (fun _ => hHa) (fun _ => hXc) (fun _ => hHc)
    (fun T => by simpa only [Fintype.sum_unique] using hXI T)
    (fun T => by simpa only [Fintype.sum_unique] using hYJ T)
  let K : Process Ω ℝ := fun t ω => Y t ω * X t ω
  have hKa : StronglyAdapted F K := fun t => (hYa t).mul (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hYc, hXc] with ω hY hX
    exact hY.mul hX
  have hI₁ : weightedLocalIto hB F hBa hind X H hXa hHa hXc hHc =
      continuousLocalIto hB F hBa hind (fun t ω => (-1 : ℝ) * K t ω)
        (fun t => (hKa t).const_mul (-1)) (hKc.mono fun _ h => continuous_const.mul h) := by
    unfold weightedLocalIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    dsimp [H, K]
    ring
  have hI₂ : weightedLocalIto hB F hBa hind Y X hYa hXa hYc hXc =
      continuousLocalIto hB F hBa hind K hKa hKc := by rfl
  have hm := continuousLocalIto_const_mul hB F hBa hind (-1) K hKa hKc
  filter_upwards [hp, hm] with ω hpω hmω
  intro T
  have ht := hpω T
  simp only [Fintype.sum_unique, hI₁, hI₂] at ht
  rw [hmω T, neg_one_mul] at ht
  have hrate (r : ℝ) : X r.toNNReal ω * Y r.toNNReal ω +
      Y r.toNNReal ω * a r.toNNReal ω + X r.toNNReal ω * H r.toNNReal ω =
      Y r.toNNReal ω * a r.toNNReal ω := by
    dsimp only [H]
    ring
  simp_rw [hrate] at ht
  have hY0 : Y 0 ω = Real.exp (-B 0 ω) := by simp [Y, U]
  rw [← hY0]
  change X T ω * Y T ω - X 0 ω * Y 0 ω = timeIntegral (fun r => Y r ω * a r ω) T
  rw [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  linarith only [ht]

end GLNSpde
