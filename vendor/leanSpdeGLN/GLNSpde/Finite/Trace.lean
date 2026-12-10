module

public import GLNSpde.Stochastic.LocalItoMartingale
public import GLNSpde.Stochastic.AmplitudeExit
import GLNSpde.Entire.GLResidual
public import MatrixBougerol.DeterministicExponentialIto

/-! The finite trace equation used for compact containment in the GL
boundary path limit. Its discount cancels the linear drift in (7). -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto

namespace GLNSpde

open Draft

/-- Summing the finite (7) drifts cancels the interaction pair by pair.
The totalized division also makes the cancellation hold at ties. -/
theorem sum_glFiniteDrift (θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, glFiniteDrift θ x i) = θ / 2 * ∑ i, x i := by
  let A (i j : Fin n) := x i * x j / (x i - x j)
  have hdiag (i : Fin n) : A i i = 0 := by simp [A]
  have hfull (i : Fin n) : (∑ j ∈ Finset.univ.erase i, A i j) = ∑ j, A i j := by
    have h := Finset.sum_erase_add Finset.univ (A i) (Finset.mem_univ i)
    simpa only [hdiag, add_zero] using h
  have hanti (i j : Fin n) : A j i = -A i j := by
    unfold A
    rw [show x j - x i = -(x i - x j) by ring, div_neg, mul_comm (x j)]
  have hzero : (∑ i, ∑ j, A i j) = 0 := by
    have h : (∑ i, ∑ j, A i j) = -(∑ i, ∑ j, A i j) := by
      calc
        _ = ∑ i, ∑ j, A j i := Finset.sum_comm
        _ = ∑ i, ∑ j, -A i j := Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hanti i j
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  simp only [glFiniteDrift, finiteInteraction, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  change θ / 2 * (∑ i, x i) + (∑ i, ∑ j ∈ Finset.univ.erase i, A i j) = _
  simp only [hfull, hzero, add_zero]

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

private theorem driverIto_diagonal_eq (hB : isBrownianFamily P F B)
    (X : Process Ω (Fin n → ℝ)) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : Time) (i : Fin n) :
    (fun ω => ∑ j, driverIto hB j (diagonalDiffusion X i j)
      (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) T ω) =ᵐ[P]
      driverIto hB i (fun t ω => X t ω i)
        (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (continuous_apply i).comp h) T := by
  have he : driverIto hB i (diagonalDiffusion X i i)
      (diagonalDiffusion_adapted hXa i i) (diagonalDiffusion_continuous hXc i i) =
    driverIto hB i (fun t ω => X t ω i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
      (hXc.mono fun _ h => (continuous_apply i).comp h) := by
    unfold driverIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    simp [diagonalDiffusion]
  have hzero (j : Fin n) : ∀ᵐ ω ∂P, ∀ t, j ≠ i →
      driverIto hB j (diagonalDiffusion X i j)
        (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) t ω = 0 := by
    by_cases hj : j = i
    · exact ae_of_all _ fun _ _ h => False.elim (h hj)
    · have hz := continuousLocalIto_of_zero (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
        (isBrownianFamily_increment_indep hB j) (diagonalDiffusion X i j)
        (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j)
        (fun _ _ => ite_eq_right hj)
      exact hz.mono fun _ hzω t _ => hzω t
  filter_upwards [ae_all_iff.mpr hzero] with ω hω
  rw [← he]
  exact Finset.sum_eq_single i (fun j _ hj => hω j T hj) (fun h => False.elim (h (Finset.mem_univ i)))

/-- Summation of the actual Brownian realization of the scaled particle
SDE gives the trace equation, with its finite family of original drivers. -/
theorem scaledGL_trace_residual (θ : ℝ) (Y : Ω → Path (WPlus n))
    (hB : isBrownianFamily P F B)
    (hYa : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun ω => Y ω t))
    (hint : ∀ᵐ ω ∂P, ∀ i t,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).1 i) volume 0 (t : ℝ))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (T : Time) :
    let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
    let hXa := stronglyAdapted_scaledRow Y hYa
    let hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
      Eventually.of_forall (continuous_scaledRow_path Y)
    (fun ω => (∑ i, X T ω i) - (∑ i, X 0 ω i) -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), θ / 2 * (∑ i, X r.toNNReal ω i)) =ᵐ[P]
      fun ω => ∑ i, driverIto hB i (fun t ω => X t ω i)
        (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (continuous_apply i).comp h) T ω := by
  dsimp only
  let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
  have hXa := stronglyAdapted_scaledRow Y hYa
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    Eventually.of_forall (continuous_scaledRow_path Y)
  have h (i : Fin n) := (scaledGLSDE_residual θ Y hB hYa hSDE i T).trans
    (driverIto_diagonal_eq hB X hXa hXc T i)
  filter_upwards [hint, ae_all_iff.mpr h] with ω hi hw
  have hi' (i : Fin n) :
      IntegrableOn (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i) (Ioc 0 (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    simpa only [X, glFiniteDrift_scaledRow] using (hi i T).const_mul ((n : ℝ)⁻¹)
  have hIntegral : (∫ r in Ioc (0 : ℝ) (T : ℝ), θ / 2 * (∑ i, X r.toNNReal ω i)) =
      ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i := by
    simp_rw [← sum_glFiniteDrift θ]
    exact integral_finsetSum _ fun i _ => hi' i
  rw [hIntegral, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => hw i

/-- Removing a constant linear drift from an actual scalar equation leaves
the exponentially discounted amplitudes against the same drivers. -/
theorem discounted_trace_residual (c : ℝ) (hB : isBrownianFamily P F B)
    (S : Process Ω ℝ) (hSa : StronglyAdapted F S)
    (hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω))
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hSI : ∀ T, (fun ω => S T ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), c * S r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, driverIto hB j (K j) (hKa j) (hKc j) T ω) :
    ∀ᵐ ω ∂P, ∀ T, expScale (-c) S T ω - S 0 ω =
      ∑ j, driverIto hB j (expScale (-c) (K j))
        (expScale_adapted F (-c) (K j) (hKa j))
        (expScale_continuous (-c) (K j) (hKc j)) T ω := by
  let E : Process Ω ℝ := fun t _ => Real.exp (-c * t)
  let a : Process Ω ℝ := fun t ω => -c * E t ω
  let b : Process Ω ℝ := fun t ω => c * S t ω
  let O : Process Ω ℝ := fun _ _ => 0
  have hEc₀ : Continuous (fun t : Time => Real.exp (-c * (t : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hEa : StronglyAdapted F E := fun _ => stronglyMeasurable_const
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) := ae_of_all _ fun _ => hEc₀
  have hOa : StronglyAdapted F O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := ae_of_all _ fun _ => continuous_const
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    ae_of_all _ fun _ s t => ((continuous_const.mul hEc₀).comp continuous_real_toNNReal).intervalIntegrable s t
  have hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t :=
    hSc.mono fun _ hω s t => ((continuous_const.mul hω).comp continuous_real_toNNReal).intervalIntegrable s t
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
      ∑ j, O r.toNNReal ω * K j r.toNNReal ω) = (fun _ : ℝ => (0 : ℝ)) := by
    funext r
    simp only [a, b, O, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  have hzero : (∑ j, weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) S O hSa hOa hSc hOc T ω) = 0 :=
    Finset.sum_eq_zero fun j _ => hnω j T
  have h := hpω T
  rw [he, integral_zero, zero_add, hzero, add_zero] at h
  have hE0 : E 0 ω = 1 := by simp [E]
  rw [hE0, one_mul] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hj : weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) E (K j) hEa (hKa j) hEc (hKc j) =
      driverIto hB j (expScale (-c) (K j)) (expScale_adapted F (-c) (K j) (hKa j))
        (expScale_continuous (-c) (K j) (hKc j)) := by
    unfold weightedLocalIto driverIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    rfl
  exact congrFun (congrFun hj T) ω

end GLNSpde
