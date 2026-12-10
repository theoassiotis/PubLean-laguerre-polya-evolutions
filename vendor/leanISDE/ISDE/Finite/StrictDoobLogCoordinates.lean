import ISDE.Finite.FiniteParticleHorizonLawUniqueness
import ISDE.Finite.StrictDoobHorizonLaw
import MatrixBougerol.CanonicalItoLeftSum

/-! Logarithmic coordinates for the strict particle martingale problem.
The logarithmic equation has constant diagonal noise. The inverse
exponential change uses the actual canonical local Itô integral. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousAdaptedPrimitive (adaptedTimePrimitive_joint_spec)
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)
open MatrixBougerol.CanonicalItoLeftSum (continuousLocalIto_leftSum_tendstoInMeasure)
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Drift of the logarithm of one strict positive particle in (4). -/
noncomputable def unscaledParticleLogDrift (η : ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  unscaledInteractingDrift η z i / z i - 1 / 2

theorem measurable_unscaledParticleLogDrift (η : ℝ) (i : Fin N) :
    Measurable (fun z : Fin N → ℝ => unscaledParticleLogDrift η z i) := by
  have h : Measurable (fun z : Fin N → ℝ => unscaledInteractingDrift η z i) := by
    unfold unscaledInteractingDrift
    apply Measurable.add
    · exact ((measurable_pi_apply i).const_mul _).add measurable_const
    · apply Finset.measurable_sum
      intro j _
      by_cases hji : j = i
      · simp only [ISDE.interaction, if_pos hji]
        exact measurable_const
      · simp only [ISDE.interaction, if_neg hji]
        exact ((measurable_pi_apply i).mul (measurable_pi_apply j)).div
          ((measurable_pi_apply i).sub (measurable_pi_apply j))
  exact (h.div (measurable_pi_apply i)).sub measurable_const

theorem continuousOn_unscaledParticleLogDrift (η : ℝ) (i : Fin N) :
    ContinuousOn (fun z : Fin N → ℝ => unscaledParticleLogDrift η z i)
      (strictPositiveFiniteChamber N) :=
  (((continuous_apply i).comp_continuousOn
    (contDiffOn_unscaledInteractingDrift η N 1).continuousOn).div
      (continuous_apply i).continuousOn (fun z hz => (hz.2 i).ne')).sub continuousOn_const

/-- The original affine paths, continued constantly after their weighted
horizon, so that strictness holds for the whole constant continuation. -/
noncomputable def strictDoobCappedRow (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (t : ℝ≥0) : (Fin N → Ω) → Fin N → ℝ :=
  independentAffineProcess D (1-η/2-(N:ℝ)) x.val (min t T)

theorem stronglyAdapted_strictDoobCappedRow (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    StronglyAdapted (independentAffineDriverFiltration D N) (strictDoobCappedRow D η x T) :=
  fun t => (measurable_independentAffineProcess_natural D _ x.val (min t T)).stronglyMeasurable.mono
    ((independentAffineDriverFiltration D N).mono (min_le_left t T))

theorem ae_strictDoobCappedRow (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T, Continuous (fun t => strictDoobCappedRow D η x T t w) ∧
      strictDoobCappedRow D η x T 0 w = x.val ∧
      ∀ t, strictDoobCappedRow D η x T t w ∈ strictPositiveFiniteChamber N := by
  filter_upwards [strictDoobHorizonLaw_ae_strict_paths D η x T] with w hw
  refine ⟨hw.1.comp (continuous_id.min continuous_const), ?_, fun t => hw.2.2 _ (min_le_right t T)⟩
  simpa only [strictDoobCappedRow, min_eq_left (zero_le : 0 ≤ T)] using hw.2.1

/-- The normalized logarithmic residual on the original sample space. -/
noncomputable def strictDoobLogNoise (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (t : ℝ≥0) (w : Fin N → Ω) (i : Fin N) : ℝ :=
  Real.log (strictDoobCappedRow D η x T t w i) - Real.log (x.val i) -
    adaptedTimePrimitive (fun u v => unscaledParticleLogDrift η (strictDoobCappedRow D η x T u v) i) t w

theorem stronglyAdapted_strictDoobLogDrift (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (i : Fin N) :
    StronglyAdapted (independentAffineDriverFiltration D N)
      (fun t w => unscaledParticleLogDrift η (strictDoobCappedRow D η x T t w) i) :=
  fun t => ((measurable_unscaledParticleLogDrift η i).comp
    (stronglyAdapted_strictDoobCappedRow D η x T t).measurable).stronglyMeasurable

theorem stronglyAdapted_strictDoobLogNoise (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    StronglyAdapted (independentAffineDriverFiltration D N) (strictDoobLogNoise D η x T) := by
  intro t
  let : MeasurableSpace (Fin N → Ω) := independentAffineDriverFiltration D N t
  exact (Measurable.of_eval fun i => ((Real.measurable_log.comp ((measurable_pi_apply i).comp
    (stronglyAdapted_strictDoobCappedRow D η x T t).measurable)).sub measurable_const).sub
      ((adaptedTimePrimitive_stronglyAdapted _ _ (stronglyAdapted_strictDoobLogDrift D η x T i) t).measurable)).stronglyMeasurable

theorem ae_continuous_strictDoobLogDrift (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (i : Fin N) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T, Continuous (fun u =>
      unscaledParticleLogDrift η (strictDoobCappedRow D η x T u w) i) :=
  (ae_strictDoobCappedRow D η x T).mono fun w hw =>
    (continuousOn_unscaledParticleLogDrift η i).comp_continuous hw.1 hw.2.2

theorem ae_continuous_strictDoobLogNoise (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T, Continuous (fun t => strictDoobLogNoise D η x T t w) := by
  let Q := strictDoobHorizonLaw D η x T
  have hA (i : Fin N) := (adaptedTimePrimitive_joint_spec Q (independentAffineDriverFiltration D N) _
    (stronglyAdapted_strictDoobLogDrift D η x T i) (ae_continuous_strictDoobLogDrift D η x T i)).2.2
  filter_upwards [ae_strictDoobCappedRow D η x T, ae_all_iff.mpr hA] with w hw hInt
  apply continuous_pi
  intro i
  have hc := ((continuous_apply i).comp hw.1).log (fun t => ((hw.2.2 t).2 i).ne')
  exact (hc.sub continuous_const).sub (hInt i).1

theorem ae_strictDoobLogNoise_zero (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    strictDoobLogNoise D η x T 0 =ᵐ[strictDoobHorizonLaw D η x T] 0 := by
  filter_upwards [ae_strictDoobCappedRow D η x T] with w hw
  ext i
  simp [strictDoobLogNoise, hw.2.1, adaptedTimePrimitive_zero]

theorem one_integral_eq_driver (D : SourceBrownianBasis N Ω P) (i : Fin N) (t : ℝ≥0) :
    continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) t =ᵐ[P] D.B i t := by
  let B := D.B i
  let I := continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const)
  have h := continuousLocalIto_leftSum_tendstoInMeasure (D.brownian i) D.filtration
    (D.adapted i) (D.independent i) (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const) t
  have hsum (n : ℕ) :
      randomLeftSum B (fun _ _ => 1) t n = (fun w => B t w - B 0 w) := by
    funext w
    change (∑ j ∈ Finset.range (n + 1), (1 : ℝ) * (B (uniformItoTime t n (j+1)) w -
      B (uniformItoTime t n j) w)) = _
    simp only [one_mul]
    rw [Finset.sum_range_sub (fun j => B (uniformItoTime t n j) w),
      uniformItoTime_zero, uniformItoTime_last]
  change TendstoInMeasure P (randomLeftSum B (fun _ _ => 1) t) atTop (I t) at h
  rw [funext hsum] at h
  have hm : Measurable (fun w => B t w - B 0 w) :=
    (((D.adapted i t).mono (D.filtration.le t)).sub
      ((D.adapted i 0).mono (D.filtration.le 0))).measurable
  have hconv : TendstoInMeasure P (fun _ : ℕ => fun w => B t w - B 0 w) atTop
      (fun w => B t w - B 0 w) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hm.aestronglyMeasurable) (ae_of_all _ fun _ => tendsto_const_nhds)
  refine (tendstoInMeasure_ae_unique h hconv).trans ((D.brownian i).eval_zero_ae_eq_zero.mono fun w hw => ?_)
  change B 0 w = 0 at hw
  exact sub_eq_self.mpr hw

end ISDE.Finite
