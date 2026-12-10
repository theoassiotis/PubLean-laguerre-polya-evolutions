module

public import GLNSpde.Draft.Processes
public import MatrixBougerol.CanonicalItoLeftSum

/-! The dyadic weak-solution formulation agrees with the checked canonical
continuous local Itô integral. The Brownian independence adapters apply to
all three finite-driver hypotheses in the reused Itô formula. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal

namespace GLNSpde

open Draft

private theorem dyadic_mesh (T : Time) (n k : ℕ) :
    uniformItoTime T (2 ^ n - 1) k = grid T n k := by
  have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  have hs : (2 : ℕ) ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hp
  have hc : ((↑((2 : ℕ) ^ n - 1) : Time) + 1) = (2 : Time) ^ n := by
    exact_mod_cast hs
  rw [uniformItoTime, grid, hc, mul_comm T]

/-- The receiver's dyadic left sums converge to the actual checked integral,
without an amplitude cap or moment assumption on the integrand. -/
theorem dyadicItoSum_tendstoInMeasure
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Process Ω ℝ} (hB : IsBrownianReal B P) (F : Filtration Time mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (K : Process Ω ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : Time) :
    TendstoInMeasure P (fun n => itoSum K B T n) atTop
      (continuousLocalIto hB F hBa hind K hKa hKc T) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hsub : Tendsto (fun n : ℕ => (2 : ℕ) ^ n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hpow
  have hmesh (n : ℕ) : randomLeftSum B K T (2 ^ n - 1) = itoSum K B T n := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    have hs : (2 : ℕ) ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hp
    funext ω
    simp only [randomLeftSum, simpleItoSum, itoSum, dyadic_mesh, hs]
  simpa only [Function.comp_def, hmesh] using
    (continuousLocalIto_leftSum_tendstoInMeasure hB F hBa hind K hKa hKc T).comp hsub

/-- Identify a dyadic weak-solution residual with the canonical integral at
each time. The uniqueness is equality almost surely on the given probability space. -/
theorem dyadicItoSum_ae_eq_continuousLocalIto
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Process Ω ℝ} (hB : IsBrownianReal B P) (F : Filtration Time mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (K : Process Ω ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : Time) {R : Ω → ℝ}
    (hR : TendstoInMeasure P (fun n => itoSum K B T n) atTop R) :
    R =ᵐ[P] continuousLocalIto hB F hBa hind K hKa hKc T :=
  tendstoInMeasure_ae_unique hR (dyadicItoSum_tendstoInMeasure hB F hBa hind K hKa hKc T)

section Brownian

variable {I Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time mΩ} {B : I → Ω → Path ℝ}

theorem isBrownianFamily_stronglyAdapted (hB : isBrownianFamily P F B) (i : I) :
    StronglyAdapted F (fun t ω => B i ω t) :=
  fun t => (hB.2.2.2.1 i t).stronglyMeasurable

theorem isBrownianFamily_increment_indep (hB : isBrownianFamily P F B)
    (i : I) (s t : Time) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B i ω t - B i ω s) (borel ℝ)) (F s) P := by
  apply indep_of_indep_of_le_left (hB.2.2.2.2 s)
  have ht : s + (t - s) = t := add_tsub_cancel_of_le hst
  conv_lhs => rw [← ht]
  exact le_iSup_of_le i (le_iSup (fun u : Time => MeasurableSpace.comap
    (fun ω => B i ω (s + u) - B i ω s) (borel ℝ)) (t - s))

theorem isBrownianFamily_cross_increment_indep (hB : isBrownianFamily P F B)
    {i j : I} (hij : i ≠ j) (s t : Time) :
    IndepFun (fun ω => B i ω t - B i ω s) (fun ω => B j ω t - B j ω s) P := by
  have hm : Measurable (fun p : Path ℝ => p t - p s) :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  exact (hB.2.1.indepFun hij).comp hm hm

theorem isBrownianFamily_joint_increment_indep (hB : isBrownianFamily P F B)
    (i j : I) (s t : Time) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => (B i ω t - B i ω s, B j ω t - B j ω s))
      inferInstance) (F s) P := by
  apply indep_of_indep_of_le_left (hB.2.2.2.2 s)
  apply Measurable.comap_le
  have hm (k : I) : @Measurable Ω ℝ
      (⨆ (i : I) (u : Time), MeasurableSpace.comap
        (fun ω => B i ω (s + u) - B i ω s) (borel ℝ)) (borel ℝ)
      (fun ω => B k ω t - B k ω s) := by
    apply measurable_iff_comap_le.mpr
    have ht : s + (t - s) = t := add_tsub_cancel_of_le hst
    conv_lhs => rw [← ht]
    exact le_iSup_of_le k (le_iSup (fun u : Time => MeasurableSpace.comap
      (fun ω => B k ω (s + u) - B k ω s) (borel ℝ)) (t - s))
  exact (hm i).prodMk (hm j)

end Brownian

end GLNSpde
