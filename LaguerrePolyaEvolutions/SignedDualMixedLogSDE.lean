module

public import LaguerrePolyaEvolutions.SignedDual
import LaguerrePolyaEvolutions.ProbeOperatorBounds
import GLNSpde.Finite.LogSDEExponentiationScalar
import MatrixBougerol.ContinuousMatrixItoProduct
import MatrixBougerol.ScalarRotationIto

/-! A Brownian realization of the signed logarithmic equation supplies
the physical weak law with the coefficients in (38) of arXiv:2611.08073v1. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open GLNSpde GLNSpde.Draft
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ScalarRotationIto
open scoped NNReal ENNReal Topology

namespace LaguerrePolyaEvolutions

/-- The drift in the logarithm of the absolute value of a signed particle.
The correction is one because the logarithmic variance rate is two. -/
def signedDualLogDrift {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  signedDualDrift a x i / x i - 1

theorem continuousOn_signedDualLogDrift {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1)) (i : Fin n) :
    ContinuousOn (fun x => signedDualLogDrift a x i) (signedDualChamber ℓ) := by
  unfold signedDualLogDrift
  exact ((continuousOn_signedDualDrift a (fun _ hx => hx.1.injective) i).div
    (continuous_apply i).continuousOn (fun _ hx => signedDualChamber_ne_zero hx i)).sub continuousOn_const

private theorem constantBrownianIto {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Process Ω ℝ}
    (hB : IsBrownianReal B P) (F : Filtration Time mΩ) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (d : ℝ) (T : Time) :
    (fun ω => d * (B T ω - B 0 ω)) =ᵐ[P]
      continuousLocalIto hB F hBa hind (fun _ _ => d)
        (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) T := by
  apply dyadicItoSum_ae_eq_continuousLocalIto hB F hBa hind
    (fun _ _ => d) (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const) T
  have he (k : ℕ) (ω : Ω) :
      itoSum (fun _ _ => d) B T k ω = d * (B T ω - B 0 ω) := by
    rw [← itoSum_one B T k ω]
    simp only [itoSum, Finset.mul_sum, one_mul]
  intro ε hε
  simp only [he, edist_self]
  simp [not_le.mpr hε]

set_option maxHeartbeats 600000 in
private theorem signedExp_of_logResidual {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B U b : Process Ω ℝ}
    (hB : IsBrownianReal B P) (F : Filtration Time mΩ) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (hUa : StronglyAdapted F U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω - timeIntegral (fun r => b r ω) T) =ᵐ[P]
        fun ω => Real.sqrt 2 * (B T ω - B 0 ω))
    (c : ℝ) (T : Time) :
    TendstoInMeasure P
      (fun m => itoSum (fun t ω => Real.sqrt 2 * (c * Real.exp (U t ω))) B T m) atTop
      (fun ω => c * Real.exp (U T ω) - c * Real.exp (U 0 ω) -
        timeIntegral (fun t => (c * Real.exp (U t ω)) * (b t ω + 1)) T) := by
  let X : Process Ω (Unit → ℝ) := fun t ω _ => U t ω
  let A : Process Ω (Unit → ℝ) := fun t ω _ => b t ω
  let K : Unit → Unit → Process Ω ℝ := fun _ _ _ _ => Real.sqrt 2
  have hXa : StronglyAdapted F X := fun t =>
    (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hUc.mono fun _ hc => continuous_pi fun _ => hc
  have hKa (i j : Unit) : StronglyAdapted F (K i j) := fun _ => stronglyMeasurable_const
  have hKc (i j : Unit) : ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω) :=
    ae_of_all _ fun _ => continuous_const
  have hXI (i : Unit) (S : Time) : (fun ω => X S ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), A r.toNNReal ω i) =ᵐ[P] fun ω => ∑ j : Unit,
      continuousLocalIto hB F hBa hind (K i j) (hKa i j) (hKc i j) S ω := by
    simpa only [X, A, K, Fintype.sum_unique, timeIntegral,
      intervalIntegral.integral_of_le S.coe_nonneg] using
      (hUI S).trans (constantBrownianIto hB F hBa hind (Real.sqrt 2) S)
  let f (x : Unit → ℝ) : ℝ := c * Real.exp (x ())
  have hf : ContDiff ℝ 2 f := by
    dsimp [f]
    fun_prop
  have h := continuous_vector_ito_C2_fixedTime
    (fun _ : Unit => B) (fun _ => hB) F (fun _ => hBa) (fun _ => hind)
    (fun j k hjk => False.elim (hjk (Subsingleton.elim j k)))
    (fun j k hjk => False.elim (hjk (Subsingleton.elim j k)))
    X A K hXa hXc (fun _ => hb) hKa hKc hXI f hf T
  have hderiv (x : ℝ) :
      HasDerivAt (fun y => c * Real.exp y) (c * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul c
  have hpart (x : Unit → ℝ) : vectorPartial f () x = c * Real.exp (x ()) :=
    scalarLift_partial _ _ hderiv x
  have hsecond (x : Unit → ℝ) : vectorSecondPartial f () () x = c * Real.exp (x ()) :=
    scalarLift_secondPartial _ _ _ hderiv hderiv x
  let H : Process Ω ℝ := fun t ω => Real.sqrt 2 * (c * Real.exp (U t ω))
  have hHa : StronglyAdapted F H := fun t =>
    ((Real.continuous_exp.comp_stronglyMeasurable (hUa t)).const_mul c).const_mul (Real.sqrt 2)
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) :=
    hUc.mono fun _ hc => ((Real.continuous_exp.comp hc).const_mul c).const_mul (Real.sqrt 2)
  have hI : partialIto hB F hBa hind X hXa hXc (K () ()) (hKa () ()) (hKc () ()) f hf () =
      continuousLocalIto hB F hBa hind H hHa hHc := by
    unfold partialIto weightedLocalIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    simp only [hpart, X, K, H]
    exact mul_comm _ _
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Fintype.sum_unique, hpart, hsecond, hI, f, X, A, K, hsqrt] at h
  apply (dyadicItoSum_tendstoInMeasure hB F hBa hind H hHa hHc T).congr_right
  filter_upwards [h, hb, hUc] with ω hω hbω hUcω
  have hg : Continuous (fun r : ℝ => c * Real.exp (U r.toNNReal ω)) :=
    ((Real.continuous_exp.comp hUcω).comp continuous_real_toNNReal).const_mul c
  have hgi : IntegrableOn (fun r : ℝ => c * Real.exp (U r.toNNReal ω)) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hg.intervalIntegrable 0 T)
  have hbi : IntegrableOn (fun r : ℝ => (c * Real.exp (U r.toNNReal ω)) * b r.toNNReal ω)
      (Ioc 0 (T : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    ((hbω 0 T).continuousOn_mul hg.continuousOn)
  rw [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  simp_rw [mul_add, mul_one]
  rw [integral_add hbi hgi]
  rw [integral_mul_const] at hω
  linarith only [hω]

private theorem measurableSet_signedChamberPaths {n : ℕ} (ℓ : Fin (n + 1)) :
    MeasurableSet {p : Path (Fin n → ℝ) | ∀ t, p t ∈ signedDualChamber ℓ} := by
  have h :
      {p : Path (Fin n → ℝ) | ∀ t, p t ∈ signedDualChamber ℓ} =
      ⋂ k : ℕ, {p : Path (Fin n → ℝ) |
        MapsTo p (Icc (0 : Time) (k : Time)) (signedDualChamber ℓ)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hp k t _ => hp t, fun hp t => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact hp k ⟨bot_le, hk⟩
  rw [h]
  exact MeasurableSet.iInter fun k =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := (0 : Time)) (b := (k : Time)))
      (isOpen_signedDualChamber ℓ)).measurableSet

/-- A continuous adapted signed path with a Brownian realization of its
logarithmic residual supplies the literal weak law in (38), with the same
Brownian family on the same filtration. -/
theorem signedDualLawSpec_of_logResidual {Ω : Type} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (a : ℝ) (ℓ : Fin (n + 1)) (u : Fin n → ℝ) (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) (Y : Ω → Path (Fin n → ℝ)) (B : Fin n → Ω → Path ℝ)
    (hY : Measurable Y) (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hstart : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = u)
    (hchamber : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, Y ω t ∈ signedDualChamber ℓ)
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hlog : ∀ i t, (fun ω => Real.log |Y ω t i| - Real.log |Y ω 0 i| -
      timeIntegral (fun r => signedDualLogDrift a (Y ω r) i) t) =ᵐ[(P : Measure Ω)]
        fun ω => Real.sqrt 2 * (B i ω t - B i ω 0)) :
    SignedDualLawSpec a ℓ u (P.map Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [startsAt, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr hstart
  · refine ⟨Ω, mΩ, P, F, Y, B, hY, rfl, ?_,
      (fun i t => (measurable_pi_apply i).comp (hYa t)), hB, ?_, ?_⟩
    · intro t
      rw [← BorelSpace.measurable_eq (α := Fin n → ℝ)]
      exact hYa t
    · filter_upwards [hchamber] with ω hω i t
      have hc : Continuous (fun r : Time => signedDualDrift a (Y ω r) i) :=
        (continuousOn_signedDualDrift a (fun _ hx => hx.1.injective) i).comp_continuous
          (Y ω).continuous hω
      exact (hc.comp continuous_real_toNNReal).intervalIntegrable 0 t
    · intro i T
      let U : Process Ω ℝ := fun t ω => Real.log |Y ω t i|
      let b : Process Ω ℝ := fun t ω => signedDualLogDrift a (Y ω t) i
      let s : ℝ := if i.val < ℓ.val then -1 else 1
      have hUa : StronglyAdapted F U := fun t =>
        (Real.measurable_log.comp (continuous_abs.measurable.comp
          ((measurable_pi_apply i).comp (hYa t)))).stronglyMeasurable
      have hUc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => U t ω) := by
        filter_upwards [hchamber] with ω hω
        exact (((continuous_apply i).comp (Y ω).continuous).abs).log
          (fun t => (abs_pos.mpr (signedDualChamber_ne_zero (hω t) i)).ne')
      have bi : ∀ᵐ ω ∂(P : Measure Ω), ∀ v w,
          IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume v w := by
        filter_upwards [hchamber] with ω hω v w
        have hc : Continuous (fun r : Time => b r ω) :=
          (continuousOn_signedDualLogDrift a ℓ i).comp_continuous (Y ω).continuous hω
        exact (hc.comp continuous_real_toNNReal).intervalIntegrable v w
      have hsign (ω : Ω) (hω : ∀ t, Y ω t ∈ signedDualChamber ℓ) (t : Time) :
          s * Real.exp (U t ω) = Y ω t i := by
        change s * Real.exp (Real.log |Y ω t i|) = _
        rw [Real.exp_log (abs_pos.mpr (signedDualChamber_ne_zero (hω t) i))]
        by_cases hi : i.val < ℓ.val
        · rw [show s = -1 from ite_eq_left hi, abs_of_neg ((hω t).2.1 i hi)]
          ring
        · rw [show s = 1 from ite_eq_right hi, abs_of_pos ((hω t).2.2 i (le_of_not_gt hi)), one_mul]
      have h := signedExp_of_logResidual (hB.2.2.1 i) F (isBrownianFamily_stronglyAdapted hB i)
        (isBrownianFamily_increment_indep hB i) hUa hUc bi (hlog i) s T
      apply h.congr
      · intro k
        filter_upwards [hchamber] with ω hω
        unfold itoSum
        simp only [hsign ω hω, signedDualDiffusion]
      · filter_upwards [hchamber] with ω hω
        have hterm (t : Time) : (s * Real.exp (U t ω)) * (b t ω + 1) =
            signedDualDrift a (Y ω t) i := by
          rw [hsign ω hω]
          change Y ω t i * (signedDualDrift a (Y ω t) i / Y ω t i - 1 + 1) = _
          rw [sub_add_cancel, mul_div_cancel₀ _ (signedDualChamber_ne_zero (hω t) i)]
        rw [show (fun t => (s * Real.exp (U t ω)) * (b t ω + 1)) =
          (fun t => signedDualDrift a (Y ω t) i) from funext hterm, hsign ω hω, hsign ω hω]
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hY.aemeasurable (measurableSet_signedChamberPaths ℓ)).mpr hchamber

/-- The same receiver for log increments relative to the nonzero initial
coordinates, as used by the signed geometric reference process. -/
theorem signedDualLawSpec_of_logIncrementResidual
    {Ω : Type} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (a : ℝ) (ℓ : Fin (n + 1)) (u : Fin n → ℝ) (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) (Y : Ω → Path (Fin n → ℝ)) (Z : Ω → Time → Fin n → ℝ)
    (B : Fin n → Ω → Path ℝ)
    (hY : Measurable Y) (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hstart : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = u)
    (hchamber : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, Y ω t ∈ signedDualChamber ℓ)
    (hZ : ∀ᵐ ω ∂(P : Measure Ω), ∀ t i, Y ω t i = u i * Real.exp (Z ω t i))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hlog : ∀ i t, (fun ω => Z ω t i - Z ω 0 i -
      timeIntegral (fun r => signedDualLogDrift a (Y ω r) i) t) =ᵐ[(P : Measure Ω)]
        fun ω => Real.sqrt 2 * (B i ω t - B i ω 0)) :
    SignedDualLawSpec a ℓ u (P.map Y) := by
  refine signedDualLawSpec_of_logResidual a ℓ u P F Y B hY hYa hstart hchamber hB ?_
  have hu : u ∈ signedDualChamber ℓ := by
    obtain ⟨ω, hω, hc⟩ := (hstart.and hchamber).exists
    simpa only [hω] using hc 0
  intro i t
  filter_upwards [hZ, hlog i t] with ω hZω hω
  have he (r : Time) : Real.log |Y ω r i| = Real.log |u i| + Z ω r i := by
    rw [hZω, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.log_mul (abs_ne_zero.mpr (signedDualChamber_ne_zero hu i)) (Real.exp_ne_zero _),
      Real.log_exp]
  change Z ω t i - Z ω 0 i - timeIntegral (fun r => signedDualLogDrift a (Y ω r) i) t =
    Real.sqrt 2 * (B i ω t - B i ω 0) at hω
  change Real.log |Y ω t i| - Real.log |Y ω 0 i| -
    timeIntegral (fun r => signedDualLogDrift a (Y ω r) i) t = _
  rw [he, he]
  linarith only [hω]

end LaguerrePolyaEvolutions
