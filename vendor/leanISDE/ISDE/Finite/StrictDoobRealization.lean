import ISDE.Finite.ParticleExponentialIto

/-! The actual equation on the weighted path space once its logarithmic
residual has been identified as Brownian through the horizon. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1400000 in
/-- An exact Brownian identification of the log residual supplies the
literal (4) on the same weighted horizon, with the original diagonal
diffusion coefficient. -/
theorem exists_strictDoobParticle_of_logNoise_basis
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (x : strictPositiveFiniteChamber N)
    (T : ℝ≥0) (hT : 0 < T)
    (B : SourceBrownianBasis N (Fin N → Ω) (strictDoobHorizonLaw D η x T))
    (hFiltration : B.filtration = independentAffineDriverFiltration D N)
    (hNoise : ∀ t ≤ T, ∀ w i, B.B i t w = strictDoobLogNoise D η x T t w i) :
    letI := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
    ∃ S : StrictParticleSolutionThrough B η x T,
      ∀ᵐ w ∂strictDoobHorizonLaw D η x T, ∀ t ≤ T,
        S.X t w = independentAffineProcess D (1-η/2-(N:ℝ)) x.val t w := by
  let Q := strictDoobHorizonLaw D η x T
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
  let X := strictDoobCappedRow D η x T
  have hXa : StronglyAdapted B.filtration X := hFiltration ▸ stronglyAdapted_strictDoobCappedRow D η x T
  have hXc : ∀ᵐ w ∂Q, Continuous (fun t => X t w) := (ae_strictDoobCappedRow D η x T).mono fun _ h => h.1
  have hStrict : ∀ᵐ w ∂Q, ∀ t ≤ T, X t w ∈ strictPositiveFiniteChamber N :=
    (ae_strictDoobCappedRow D η x T).mono fun _ h t _ => h.2.2 t
  have hInit : X 0 =ᵐ[Q] fun _ => x.val := (ae_strictDoobCappedRow D η x T).mono fun _ h => h.2.1
  have hCoord (i : Fin N) :
      ∀ᵐ w ∂Q, ∀ t ≤ T, X t w i = x.val i +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) +
          unscaledParticleLocalIto B X hXa hXc i t w := by
    let a (t : ℝ≥0) (w : Fin N → Ω) := unscaledParticleLogDrift η (X t w) i
    have haa : StronglyAdapted B.filtration a :=
      hFiltration ▸ stronglyAdapted_strictDoobLogDrift D η x T i
    have hac : ∀ᵐ w ∂Q, Continuous (fun t => a t w) := ae_continuous_strictDoobLogDrift D η x T i
    let Z (t : ℝ≥0) (w : Fin N → Ω) := Real.log (x.val i) + B.B i t w + adaptedTimePrimitive a t w
    let U (t : ℝ≥0) (w : Fin N → Ω) := Real.exp (Z t w)
    have hUa : StronglyAdapted B.filtration U := fun t =>
      Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_const.add (B.adapted i t)).add
          (adaptedTimePrimitive_stronglyAdapted B.filtration a haa t))
    have hUc : ∀ᵐ w ∂Q, Continuous (fun t => U t w) := by
      filter_upwards [(B.brownian i).cont,(adaptedTimePrimitive_spec Q a hac).2] with w hbc hap
      exact Real.continuous_exp.comp ((continuous_const.add hbc).add hap)
    have hU := exp_additiveDriver_sde B i (Real.log (x.val i)) a haa hac
    have hEq : ∀ᵐ w ∂Q, ∀ t ≤ T, U t w = X t w i := by
      filter_upwards [ae_strictDoobCappedRow D η x T] with w hw t ht
      have hz : Z t w = Real.log (X t w i) := by
        change Real.log (x.val i) + B.B i t w + adaptedTimePrimitive a t w = _
        rw [hNoise t ht w i]
        change Real.log (x.val i) + (Real.log (X t w i) - Real.log (x.val i) -
          adaptedTimePrimitive a t w) + adaptedTimePrimitive a t w = _
        ring
      change Real.exp (Z t w) = _
      rw [hz,Real.exp_log ((hw.2.2 t).2 i)]
    have hLoc := continuousLocalIto_prefix_locality (B.brownian i) B.filtration
      (B.adapted i) (B.independent i) U (fun t w => X t w i) hUa
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)) hUc
      (hXc.mono fun _ hc => (continuous_apply i).comp hc)
    filter_upwards [hEq,hU,hLoc,ae_strictDoobCappedRow D η x T] with w he hU hloc hw t ht
    have hIt := hU t
    change U t w = Real.exp (Real.log (x.val i)) +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), U r.toNNReal w * (a r.toNNReal w + 1/2)) +
      continuousLocalIto (B.brownian i) B.filtration (B.adapted i) (B.independent i) U hUa hUc t w at hIt
    rw [he t ht, Real.exp_log (x.property.2 i), hloc T he t ht] at hIt
    have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), U r.toNNReal w * (a r.toNNReal w + 1/2)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal w) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hu : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      change U r.toNNReal w * (a r.toNNReal w + 1/2) = _
      rw [he _ hu]
      change X r.toNNReal w i * (unscaledInteractingDrift η (X r.toNNReal w) i /
        X r.toNNReal w i - 1/2 + 1/2) = _
      rw [sub_add_cancel, mul_div_cancel₀ _ ((hw.2.2 _).2 i).ne']
    rwa [hDrift] at hIt
  have hAll := (ae_all_iff.mpr hCoord).mono fun w hw t ht i => hw i t ht
  refine ⟨⟨X,hXa,hXc,hStrict,hInit,hAll⟩,?_⟩
  exact Eventually.of_forall fun w t ht => by
    simp only [X,strictDoobCappedRow,min_eq_left ht]

end ISDE.Finite
