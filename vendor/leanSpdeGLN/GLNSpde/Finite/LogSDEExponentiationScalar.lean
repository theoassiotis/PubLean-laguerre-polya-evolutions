module

public import GLNSpde.Finite.LogParticleDrift
public import GLNSpde.Finite.ParticleIto
public import GLNSpde.Finite.PositiveLogChamber
public import MatrixBougerol.GeneralContinuousVectorIto
import MatrixBougerol.ScalarRotationIto
import MatrixBougerol.ContinuousMatrixItoProduct

/-! Exponentiation of the logarithmic realization of (7), with the original
real Brownian drivers and the exact one-half Itô correction. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal MatrixBougerol.GeneralContinuousVectorIto
open MatrixBougerol.LocalFiniteDriverItoSums MatrixBougerol.ScalarRotationIto

namespace GLNSpde
open Draft

/-- Constant-integrand dyadic sums telescope without a limiting argument. -/
theorem itoSum_one {Ω : Type} (B : Process Ω ℝ) (T : Time) (m : ℕ) (ω : Ω) :
    itoSum (fun _ _ => 1) B T m ω = B T ω - B 0 ω := by
  simp only [itoSum, one_mul]
  rw [show (∑ j ∈ Finset.range (2 ^ m), (B (grid T m (j + 1)) ω - B (grid T m j) ω)) =
    B (grid T m (2 ^ m)) ω - B (grid T m 0) ω from
      Finset.sum_range_sub (fun j => B (grid T m j) ω) (2 ^ m)]
  have hp : ((2 : Time) ^ m) ≠ 0 := by positivity
  simp [grid, hp]

/-- Integrating the constant one against a Brownian motion gives its actual
increment on the supplied probability space. -/
theorem continuousLocalIto_one {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Process Ω ℝ}
    (hB : IsBrownianReal B P) (F : Filtration Time mΩ) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (T : Time) :
    (fun ω => B T ω - B 0 ω) =ᵐ[(P : Measure Ω)]
      continuousLocalIto hB F hBa hind (fun _ _ => 1)
        (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) T := by
  apply dyadicItoSum_ae_eq_continuousLocalIto hB F hBa hind
    (fun _ _ => 1) (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) T
  intro ε hε
  simp only [itoSum_one, edist_self]
  simp [not_le.mpr hε]

/-- The exponential Itô identity with an arbitrary integrable logarithmic
drift and unit Brownian diffusion. -/
theorem exp_of_additiveBrownian_residual
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B U a : Process Ω ℝ} (hB : IsBrownianReal B P)
    (F : Filtration Time mΩ) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (hUa : StronglyAdapted F U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[(P : Measure Ω)]
        fun ω => B T ω - B 0 ω)
    (T : Time) :
    (fun ω => Real.exp (U T ω) - Real.exp (U 0 ω) -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (U r.toNNReal ω) * (a r.toNNReal ω + 1 / 2)) =ᵐ[(P : Measure Ω)]
      continuousLocalIto hB F hBa hind (fun t ω => Real.exp (U t ω))
        (fun t => Real.continuous_exp.comp_stronglyMeasurable (hUa t))
        (hUc.mono fun _ hc => Real.continuous_exp.comp hc) T := by
  let X : Process Ω (Unit → ℝ) := fun t ω _ => U t ω
  let A : Process Ω (Unit → ℝ) := fun t ω _ => a t ω
  let K : Unit → Unit → Process Ω ℝ := fun _ _ _ _ => 1
  have hXa : StronglyAdapted F X := fun t =>
    (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hUc.mono fun _ hc => continuous_pi fun _ => hc
  have hKa (_ _ : Unit) : StronglyAdapted F (K () ()) := fun _ => stronglyMeasurable_const
  have hKc (_ _ : Unit) : ∀ᵐ ω ∂P, Continuous (fun t => K () () t ω) :=
    ae_of_all _ fun _ => continuous_const
  have hXI (_ : Unit) (S : Time) :
      (fun ω => X S ω () - X 0 ω () - ∫ r in Ioc (0 : ℝ) (S : ℝ), A r.toNNReal ω ()) =ᵐ[(P : Measure Ω)]
        fun ω => ∑ _j : Unit, continuousLocalIto hB F hBa hind (K () ()) (hKa () ()) (hKc () ()) S ω := by
    simpa only [X, A, Fintype.sum_unique] using (hUI S).trans (continuousLocalIto_one hB F hBa hind S)
  let f (x : Unit → ℝ) : ℝ := Real.exp (x ())
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have h := continuous_vector_ito_C2_fixedTime
    (fun _ : Unit => B) (fun _ => hB) F (fun _ => hBa) (fun _ => hind)
    (fun j k hjk => False.elim (hjk (Subsingleton.elim _ _)))
    (fun j k hjk => False.elim (hjk (Subsingleton.elim _ _)))
    X A K hXa hXc (fun _ => ha) hKa hKc hXI f hf T
  have hpart (x : Unit → ℝ) : vectorPartial f () x = Real.exp (x ()) :=
    scalarLift_partial _ _ Real.hasDerivAt_exp x
  have hsecond (x : Unit → ℝ) : vectorSecondPartial f () () x = Real.exp (x ()) :=
    scalarLift_secondPartial _ _ _ Real.hasDerivAt_exp Real.hasDerivAt_exp x
  have hInt : partialIto hB F hBa hind X hXa hXc (K () ()) (hKa () ()) (hKc () ()) f hf () =
      continuousLocalIto hB F hBa hind (fun t ω => Real.exp (U t ω))
        (fun t => Real.continuous_exp.comp_stronglyMeasurable (hUa t))
        (hUc.mono fun _ hc => Real.continuous_exp.comp hc) := by
    unfold partialIto weightedLocalIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    simp only [hpart, X, K, mul_one]
  simp only [Fintype.sum_unique, hpart, hsecond, hInt, f, X, A, K, mul_one] at h
  filter_upwards [h, ha, hUc] with ω hω haω hcω
  have hi : IntegrableOn (fun r : ℝ => Real.exp (U r.toNNReal ω) * a r.toNNReal ω)
      (Ioc 0 (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    exact (haω 0 T).continuousOn_mul ((Real.continuous_exp.comp hcω).comp
      continuous_real_toNNReal).continuousOn
  have he : IntegrableOn (fun r : ℝ => Real.exp (U r.toNNReal ω)) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((Real.continuous_exp.comp hcω).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have heq : (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (U r.toNNReal ω) * (a r.toNNReal ω + 1 / 2)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (U r.toNNReal ω) * a r.toNNReal ω) +
        1 / 2 * ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (U r.toNNReal ω) := by
    simp_rw [mul_add, mul_comm _ (1 / 2 : ℝ)]
    rw [integral_add hi (he.const_mul _), integral_const_mul]
  rw [heq]
  linarith only [hω]


end GLNSpde
