module

public import GLNSpde.Finite.ZeroTailAbsorption

/-! The actual scalar tail equation used for quantitative boundary control. -/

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

def glTailDiffusion (k : ℕ) (X : Process Ω (Fin n → ℝ)) (j : Fin n) : Process Ω ℝ :=
  fun t ω => if k ≤ j.val then X t ω j else 0

theorem glTailDiffusion_adapted (k : ℕ) (X : Process Ω (Fin n → ℝ))
    (ha : StronglyAdapted F X) (j : Fin n) : StronglyAdapted F (glTailDiffusion k X j) := by
  by_cases hj : k ≤ j.val
  · have he : glTailDiffusion k X j = fun t ω => X t ω j := by
      funext t ω
      exact ite_eq_left hj
    rw [he]
    exact fun t => (continuous_apply j).comp_stronglyMeasurable (ha t)
  · have he : glTailDiffusion k X j = fun _ _ => 0 := by
      funext t ω
      exact ite_eq_right hj
    rw [he]
    exact fun _ => stronglyMeasurable_const

omit [IsProbabilityMeasure P] in
theorem glTailDiffusion_continuous (k : ℕ) (X : Process Ω (Fin n → ℝ))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (j : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => glTailDiffusion k X j t ω) := by
  by_cases hj : k ≤ j.val
  · simpa only [glTailDiffusion, ite_eq_left hj, Function.comp_def] using
      hc.mono fun _ hc => (continuous_apply j).comp hc
  · simp only [glTailDiffusion, ite_eq_right hj, continuous_const, eventually_true]

private theorem driverIto_tail (k : ℕ) (hB : isBrownianFamily P F B)
    (X : Process Ω (Fin n → ℝ)) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (j : Fin n) :
    ∀ᵐ ω ∂P, ∀ t,
      driverIto hB j (glTailDiffusion k X j) (glTailDiffusion_adapted k X hXa j)
        (glTailDiffusion_continuous k X hXc j) t ω =
      if k ≤ j.val then driverIto hB j (fun t ω => X t ω j)
        (fun t => (continuous_apply j).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (continuous_apply j).comp hc) t ω else 0 := by
  by_cases hj : k ≤ j.val
  · have he : driverIto hB j (glTailDiffusion k X j) (glTailDiffusion_adapted k X hXa j)
        (glTailDiffusion_continuous k X hXc j) =
      driverIto hB j (fun t ω => X t ω j)
        (fun t => (continuous_apply j).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (continuous_apply j).comp hc) := by
      unfold driverIto
      apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
      funext t ω
      exact ite_eq_left hj
    exact ae_of_all _ fun ω t => by rw [he, ite_eq_left hj]
  · have hz := continuousLocalIto_of_zero (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (glTailDiffusion k X j) (glTailDiffusion_adapted k X hXa j)
      (glTailDiffusion_continuous k X hXc j) (fun _ _ => ite_eq_right hj)
    exact hz.mono fun _ hω t => by simpa only [driverIto, ite_eq_right hj] using hω t

theorem finiteGLTail_residual (θ : ℝ) (k : ℕ) (Y : Ω → Path (WPlus n))
    (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).1 i) volume 0 (t : ℝ))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (X : Process Ω (Fin n → ℝ)) (hX : X = fun t ω => (Y ω t).1)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (T : Time) :
    (fun ω => glTailMass k (X T ω) - glTailMass k (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i ∈ glTailIndices n k, glFiniteDrift θ (X r.toNNReal ω) i) =ᵐ[P]
      fun ω => ∑ j, driverIto hB j (glTailDiffusion k X j) (glTailDiffusion_adapted k X hXa j)
        (glTailDiffusion_continuous k X hXc j) T ω := by
  have hcoord (i : Fin n) := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun t ω => X t ω i) (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (continuous_apply i).comp hc) T (by simpa only [hX] using hSDE i T)
  filter_upwards [hint, ae_all_iff.mpr hcoord, ae_all_iff.mpr (driverIto_tail k hB X hXa hXc)]
    with ω hi hcoordω htail
  have hint' (i : Fin n) : IntegrableOn (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i)
      (Ioc 0 (T : ℝ)) := by
    rw [hX]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hi i T)
  have hIntegral : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      ∑ i ∈ glTailIndices n k, glFiniteDrift θ (X r.toNNReal ω) i) =
      ∑ i ∈ glTailIndices n k, ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i :=
    integral_finsetSum _ fun i _ => hint' i
  rw [hIntegral, glTailMass, glTailMass, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hc (i : Fin n) : X T ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i) =
        driverIto hB i (fun t ω => X t ω i)
          (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
          (hXc.mono fun _ hc => (continuous_apply i).comp hc) T ω := by
    simpa only [hX, timeIntegral, driverIto, intervalIntegral.integral_of_le T.coe_nonneg]
      using hcoordω i
  simp_rw [hc, htail]
  simp only [glTailIndices, Finset.sum_filter]

end GLNSpde
