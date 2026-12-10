import ISDE.Finite.ParticleLogGenerator
import ISDE.Finite.StrictDoobTestMartingale
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The ordinary integrating factor for a directional logarithmic test. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem stronglyAdapted_strictDoobCappedRow_capped (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    StronglyAdapted (strictDoobCappedFiltration D N T) (strictDoobCappedRow D η x T) :=
  fun t => (measurable_independentAffineProcess_natural D _ x.val (min t T)).stronglyMeasurable

/-- The log drift paired against a fixed real vector. -/
noncomputable def strictDoobPhaseRate (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ)
    (t : ℝ≥0) (w : Fin N → Ω) : ℝ :=
  particleLogDirectionalDrift η θ (strictDoobCappedRow D η x T t w)

theorem stronglyAdapted_strictDoobPhaseRate (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) :
    StronglyAdapted (strictDoobCappedFiltration D N T) (strictDoobPhaseRate D η x T θ) := by
  intro t
  change StronglyMeasurable[strictDoobCappedFiltration D N T t]
    (fun w => ∑ i, θ i * unscaledParticleLogDrift η (strictDoobCappedRow D η x T t w) i)
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    stronglyMeasurable_const.mul ((measurable_unscaledParticleLogDrift η i).comp
      (stronglyAdapted_strictDoobCappedRow_capped D η x T t).measurable).stronglyMeasurable

theorem ae_continuous_strictDoobPhaseRate (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T, Continuous (fun t => strictDoobPhaseRate D η x T θ t w) :=
  (ae_strictDoobCappedRow D η x T).mono fun w hw =>
    (continuousOn_particleLogDirectionalDrift η θ).comp_continuous hw.1 hw.2.2

/-- The complex exponential of the logarithmic observable before its drift
has been subtracted. -/
noncomputable def strictDoobUncompensatedPhase (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ)
    (t : ℝ≥0) (w : Fin N → Ω) : ℂ :=
  Complex.exp ((particleLogPhase θ x.val (strictDoobCappedRow D η x T t w) : ℂ) * Complex.I)

theorem stronglyAdapted_strictDoobUncompensatedPhase (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) :
    StronglyAdapted (strictDoobCappedFiltration D N T) (strictDoobUncompensatedPhase D η x T θ) := by
  intro t
  have h := (stronglyAdapted_strictDoobCappedRow_capped D η x T t).measurable
  have hPhase : Measurable[strictDoobCappedFiltration D N T t] (fun w =>
      particleLogPhase θ x.val (strictDoobCappedRow D η x T t w)) := by
    unfold particleLogPhase
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((Real.measurable_log.comp ((measurable_pi_apply i).comp h)).sub measurable_const)
  exact ((Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hPhase).mul_const Complex.I))).stronglyMeasurable

theorem ae_continuous_strictDoobUncompensatedPhase (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T,
      Continuous (fun t => strictDoobUncompensatedPhase D η x T θ t w) := by
  have hPhase : ContinuousOn (particleLogPhase θ x.val) (strictPositiveFiniteChamber N) :=
    fun z hz => (contDiffAt_particleLogPhase θ x.val hz).continuousAt.continuousWithinAt
  filter_upwards [ae_strictDoobCappedRow D η x T] with w hw
  exact ((Complex.continuous_ofReal.comp (hPhase.comp_continuous hw.1 hw.2.2)).mul_const _).cexp

@[simp] theorem norm_strictDoobUncompensatedPhase (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) (t : ℝ≥0)
    (w : Fin N → Ω) : ‖strictDoobUncompensatedPhase D η x T θ t w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The ordinary complex integrating factor with Gaussian quadratic rate. -/
noncomputable def strictDoobPhaseMultiplier {Ξ : Type*} (rate : ℝ) (κ : ℝ≥0 → Ξ → ℝ)
    (t : ℝ≥0) (w : Ξ) : ℂ :=
  Complex.exp (((rate*(t:ℝ):ℝ):ℂ) - (adaptedTimePrimitive κ t w : ℂ)*Complex.I)

theorem stronglyAdapted_strictDoobPhaseMultiplier {Ξ : Type*} {mΞ : MeasurableSpace Ξ}
    (ℱ : Filtration ℝ≥0 mΞ) (rate : ℝ) (κ : ℝ≥0 → Ξ → ℝ) (hκ : StronglyAdapted ℱ κ) :
    StronglyAdapted ℱ (strictDoobPhaseMultiplier rate κ) := fun t =>
  Complex.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.sub
    ((Complex.continuous_ofReal.comp_stronglyMeasurable
      (adaptedTimePrimitive_stronglyAdapted ℱ κ hκ t)).mul_const _))

theorem ae_continuous_strictDoobPhaseMultiplier {Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Measure Ξ) (rate : ℝ) (κ : ℝ≥0 → Ξ → ℝ)
    (hc : ∀ᵐ w ∂Q, Continuous (fun t => κ t w)) :
    ∀ᵐ w ∂Q, Continuous (fun t => strictDoobPhaseMultiplier rate κ t w) := by
  filter_upwards [(adaptedTimePrimitive_spec Q κ hc).2] with w hw
  exact ((Complex.continuous_ofReal.comp (NNReal.continuous_coe.const_mul rate)).sub
    ((Complex.continuous_ofReal.comp hw).mul_const _)).cexp

@[simp] theorem norm_strictDoobPhaseMultiplier {Ξ : Type*} (rate : ℝ) (κ : ℝ≥0 → Ξ → ℝ)
    (t : ℝ≥0) (w : Ξ) : ‖strictDoobPhaseMultiplier rate κ t w‖ = Real.exp (rate * (t:ℝ)) := by
  simp [strictDoobPhaseMultiplier, Complex.norm_exp, Complex.mul_re]

theorem hasDerivAt_strictDoobPhaseMultiplier {Ξ : Type*} (rate : ℝ) (κ : ℝ≥0 → Ξ → ℝ)
    (w : Ξ) (hc : Continuous (fun t => κ t w)) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => strictDoobPhaseMultiplier rate κ u.toNNReal w)
      (((rate:ℂ) - (κ r.toNNReal w : ℂ)*Complex.I) * strictDoobPhaseMultiplier rate κ r.toNNReal w) r := by
  have hA := MatrixBougerol.ContinuousAdaptedPrimitive.adaptedTimePrimitive_hasDerivAt_pos κ w hc
    r.toNNReal (Real.toNNReal_pos.mpr hr)
  have hr0 : (r.toNNReal:ℝ) = r := Real.coe_toNNReal _ hr.le
  rw [hr0] at hA
  have hLin : HasDerivAt (fun u : ℝ => rate * (u.toNNReal : ℝ)) rate r := by
    have h : HasDerivAt (fun u : ℝ => rate * u) rate r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul rate)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with u hu
    simp only [id_eq,Real.coe_toNNReal _ hu.le]
  have he := ((hLin.ofReal_comp).sub (hA.ofReal_comp.mul_const Complex.I)).hasFDerivAt.cexp.hasDerivAt
  simpa [strictDoobPhaseMultiplier,mul_comm] using he

/-- Exact linearity of the ordinary logarithmic drift primitive on the
weighted paths. -/
theorem ae_strictDoobPhase_mul_eq_logNoise (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (θ : Fin N → ℝ) (rate : ℝ) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T, ∀ t,
      strictDoobPhaseMultiplier rate (strictDoobPhaseRate D η x T θ) t w *
        strictDoobUncompensatedPhase D η x T θ t w =
      Complex.exp (((rate*(t:ℝ):ℝ):ℂ) +
        ((∑ i, θ i * strictDoobLogNoise D η x T t w i : ℝ):ℂ)*Complex.I) := by
  let Q := strictDoobHorizonLaw D η x T
  let X := strictDoobCappedRow D η x T
  let a (i : Fin N) (t : ℝ≥0) (w : Fin N → Ω) := unscaledParticleLogDrift η (X t w) i
  let κ := strictDoobPhaseRate D η x T θ
  have hi (i : Fin N) : ∀ᵐ w ∂Q, Continuous (fun t => a i t w) :=
    ae_continuous_strictDoobLogDrift D η x T i
  have hκ : ∀ᵐ w ∂Q, ∀ t, adaptedTimePrimitive κ t w = ∫ r in Ioc (0:ℝ) (t:ℝ), κ r.toNNReal w :=
    (adaptedTimePrimitive_spec Q κ (ae_continuous_strictDoobPhaseRate D η x T θ)).1
  have hA (i : Fin N) :
      ∀ᵐ w ∂Q, ∀ t, adaptedTimePrimitive (a i) t w = ∫ r in Ioc (0:ℝ) (t:ℝ), a i r.toNNReal w :=
    (adaptedTimePrimitive_spec Q (a i) (hi i)).1
  filter_upwards [ae_all_iff.mpr hi,ae_all_iff.mpr hA,hκ] with w hc ha hk t
  have hLinear : adaptedTimePrimitive κ t w = ∑ i, θ i * adaptedTimePrimitive (a i) t w := by
    rw [hk t]
    simp_rw [fun i => ha i t]
    change (∫ r in Ioc (0:ℝ) (t:ℝ), ∑ i, θ i * a i r.toNNReal w) = _
    have hi' (i : Fin N) : IntegrableOn (fun r : ℝ => θ i * a i r.toNNReal w) (Ioc 0 (t:ℝ)) :=
      (((hc i).comp continuous_real_toNNReal).const_mul (θ i)).intervalIntegrable 0 t |>.1
    rw [integral_finsetSum Finset.univ (fun i _ => hi' i)]
    simp only [integral_const_mul]
  have hProjection : (∑ i, θ i * strictDoobLogNoise D η x T t w i) =
      particleLogPhase θ x.val (X t w) - adaptedTimePrimitive κ t w := by
    rw [hLinear]
    simp only [strictDoobLogNoise, particleLogPhase, X, a, mul_sub, sum_sub_distrib]
  rw [strictDoobPhaseMultiplier,strictDoobUncompensatedPhase,← Complex.exp_add,hProjection]
  change Complex.exp (((rate*(t:ℝ):ℝ):ℂ) - (adaptedTimePrimitive κ t w : ℂ)*Complex.I +
      (particleLogPhase θ x.val (X t w) : ℂ)*Complex.I) = _
  push_cast
  congr 1
  ring

end ISDE.Finite
