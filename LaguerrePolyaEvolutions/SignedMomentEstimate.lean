module

public import LaguerrePolyaEvolutions.SignedCovariationSeries
public import LaguerrePolyaEvolutions.StateCompactness
public import GLNSpde.Stochastic.AmplitudeExit
public import GLNSpde.Stochastic.GoodAmplitudeExit
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Grönwall and removal of the stops for the exponent-two use of Lemma 2.4
in Proposition 3.3. The size characteristics and stopped energy estimates
are derived in `SignedSizeCharacteristicsProof` and `SignedStoppedEnergyOfCharacteristics`. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

noncomputable def signedSizeDrift (a b : ℝ) (g : E) : ℝ :=
  2+4*b*signedGamma g+(2-4*a)*signedSize g

noncomputable def signedSizeResidual {Ω : Type*} (a b : ℝ) (X : Ω → Path E)
    (t : Time) (ω : Ω) : ℝ :=
  signedSize (X ω t)-signedSize (X ω 0)-
    timeIntegral (fun r => signedSizeDrift a b (X ω r)) t

noncomputable def signedSizeSquareResidual {Ω : Type*} (a b : ℝ) (X : Ω → Path E)
    (t : Time) (ω : Ω) : ℝ :=
  signedSizeResidual a b X t ω ^ 2-
    timeIntegral (fun r => (signedSizeCovarianceCoefficient (X ω r)).re) t

/-- Exact process-level premise (26)–(27), on the given original filtration.
Derivation from the weak solution, differentiated brackets and Itô is separate. -/
structure SignedSizeCharacteristics {Ω : Type} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Filtration Time m) (a b : ℝ) (X : Ω → Path E) : Prop where
  usual : UsualConditions (P : Measure Ω) F
  measurable : Measurable X
  adapted : ∀ t, @Measurable Ω E (F t) (borel E) (fun ω => X ω t)
  residual_local : isLocalMartingale (P : Measure Ω) F (signedSizeResidual a b X)
  square_residual_local : isLocalMartingale (P : Measure Ω) F (signedSizeSquareResidual a b X)
  covariance_integrable : ∀ᵐ ω ∂(P : Measure Ω), ∀ t : Time,
    IntervalIntegrable (fun r : ℝ => (signedSizeCovarianceCoefficient (X ω r.toNNReal)).re)
      volume 0 (t : ℝ)

lemma signedSizeCharacteristics_bracket_bound (g : E) :
    (signedSizeCovarianceCoefficient g).re ≤ 16*signedSize g^2 := by
  simpa only [signedSize] using signedSizeCovarianceCoefficient_re_le g

lemma signedSizeCharacteristics_drift_bound (a b : ℝ) (g : E) :
    |signedSizeDrift a b g| ≤ (2+4*|b|+|2-4*a|)*(1+signedSize g) := by
  simpa only [signedSizeDrift, signedSize, add_assoc] using signedSize_drift_abs_le a b g

/-- The actual continuous size path. -/
noncomputable def signedSizePath (p : Path E) : Path ℝ :=
  ⟨fun t => signedSize (p t), continuous_signedSize.comp p.continuous⟩

/-- The nonnegative shifted size used in (28). -/
noncomputable def shiftedSignedSizePath (p : Path E) : Path ℝ :=
  ⟨fun t => 1+signedSize (p t), continuous_const.add (continuous_signedSize.comp p.continuous)⟩

noncomputable def stoppedRealPath (p : Path ℝ) (σ : Time) : Path ℝ :=
  ⟨fun t => p (min t σ), p.continuous.comp (continuous_id.min continuous_const)⟩

/-- The amplitude cutoff remains a stopping time in the original filtration. -/
theorem isStoppingTime_signedSizeExit {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} (X : Ω → Path E)
    (hX : ∀ t, @Measurable Ω E (F t) (borel E) (fun ω => X ω t)) (n : ℕ) :
    IsStoppingTime F (fun ω =>
      (GLNSpde.amplitudeExit (signedSizePath (X ω)) n : WithTop Time)) := by
  apply GLNSpde.isStoppingTime_amplitudeExit
  intro t
  have ht := hX t
  rw [← BorelSpace.measurable_eq (α := E)] at ht
  exact measurable_signedSize.comp ht

/-- Restricting expectation to an original `F₀` event preserves every true
martingale on the same filtration. No new filtration or completion is introduced. -/
theorem martingale_restrict_initial_event {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : Martingale M F μ) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    Martingale M F (μ.restrict A) := by
  have hi (t : Time) : Integrable (M t) (μ.restrict A) := (hM.integrable t).integrableOn
  refine ⟨hM.stronglyAdapted, fun s t hst =>
    (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
      (fun _ _ _ => (hi s).integrableOn) ?_ (hM.stronglyAdapted s).aestronglyMeasurable).symm⟩
  intro B hB _
  have hBm : MeasurableSet B := F.le s B hB
  simp only [Measure.restrict_restrict hBm]
  exact hM.setIntegral_eq hst (hB.inter (F.mono bot_le A hA))

/-- The source localising sequence also works after an initial-event cutoff. -/
theorem localMartingale_restrict_initial_event {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : isLocalMartingale μ F M) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    isLocalMartingale (μ.restrict A) F M := by
  obtain ⟨τ, hτ, hex, hstopped⟩ := hM
  exact ⟨τ, hτ, ae_restrict_of_ae hex,
    fun n => martingale_restrict_initial_event (hstopped n) hA⟩

/-- Both size-characteristic martingales retain their original filtration when
expectations are cut off by an `F₀` event, exactly as in the proof of (28). -/
theorem SignedSizeCharacteristics.initial_event {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    isLocalMartingale ((P : Measure Ω).restrict A) F (signedSizeResidual a b X) ∧
      isLocalMartingale ((P : Measure Ω).restrict A) F (signedSizeSquareResidual a b X) :=
  ⟨localMartingale_restrict_initial_event h.residual_local hA,
    localMartingale_restrict_initial_event h.square_residual_local hA⟩

/-- Once the cutoff exceeds the horizon, it leaves the entire prefix unchanged. -/
theorem prefixNorm_stoppedRealPath_eq (p : Path ℝ) {T σ : Time} (h : T ≤ σ) :
    GLNSpde.prefixNorm T (stoppedRealPath p σ) = GLNSpde.prefixNorm T p := by
  let : CompactSpace (Icc (0 : Time) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let window : C(Icc (0 : Time) T, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : (stoppedRealPath p σ).comp window = p.comp window := by
    ext t
    exact congrArg p (min_eq_left (t.2.2.trans h))
  exact congrArg (fun q : C(Icc (0 : Time) T, ℝ) => ‖q‖) he

/-- The source cutoffs eventually leave every finite shifted-size prefix unchanged. -/
theorem signedSizeExit_prefix_eventually_eq (p : Path E) (T : Time) :
    ∀ᶠ n : ℕ in atTop,
      GLNSpde.prefixNorm T (stoppedRealPath (shiftedSignedSizePath p)
        (GLNSpde.amplitudeExit (signedSizePath p) n)) =
      GLNSpde.prefixNorm T (shiftedSignedSizePath p) := by
  filter_upwards [GLNSpde.amplitudeExit_eventually_ge (signedSizePath p) T] with n hn
  exact prefixNorm_stoppedRealPath_eq _ hn

/-- Integral Grönwall, in a form matching the stopped supremum-moment inequality. -/
theorem le_exp_of_le_const_add_integral {u : ℝ → ℝ} (hu : Continuous u)
    {A K T : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (_hT : 0 ≤ T)
    (hun : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hvol : ∀ t ∈ Icc 0 T, u t ≤ A+K*∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Icc 0 T, u t ≤ A*Real.exp (K*t) := by
  let v : ℝ → ℝ := fun t => A+K*∫ s in (0 : ℝ)..t, u s
  have hvd (t : ℝ) : HasDerivAt v (K*u t) t := by
    exact ((intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt).const_mul K).const_add A
  have hv : Differentiable ℝ v := fun t => (hvd t).differentiableAt
  have hvc : Continuous v := hv.continuous
  have hvn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ v t := by
    apply add_nonneg hA
    apply mul_nonneg hK
    exact intervalIntegral.integral_nonneg ht.1 (fun s hs => hun s ⟨hs.1, hs.2.trans ht.2⟩)
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) : ‖K*u t‖ ≤ K*‖v t‖+0 := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hun t ht')),
      Real.norm_eq_abs, abs_of_nonneg (hvn t ht'), add_zero]
    exact mul_le_mul_of_nonneg_left (hvol t ht') hK
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (δ := A) (K := K) (ε := 0)
    (a := 0) (b := T) hvc.continuousOn
    (fun t _ => (hvd t).hasDerivWithinAt) (by simp [v, abs_of_nonneg hA]) hbound
  intro t ht
  have hg := hG t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hvn t ht), gronwallBound_ε0, sub_zero] at hg
  exact (hvol t ht).trans hg

noncomputable def signedSizeInitialSecondMoment {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path E) : ℝ :=
  ∫ ω in A, (1+signedSize (X ω 0))^2 ∂P

noncomputable def signedSizeStoppedSupSquare {Ω : Type} (X : Ω → Path E)
    (n : ℕ) (t : Time) (ω : Ω) : ℝ :=
  GLNSpde.prefixNorm t (stoppedRealPath (shiftedSignedSizePath (X ω))
    (GLNSpde.amplitudeExit (signedSizePath (X ω)) n)) ^ 2

noncomputable def signedSizeStoppedSecondMoment {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path E) (n : ℕ) (t : Time) : ℝ :=
  ∫ ω in A, signedSizeStoppedSupSquare X n t ω ∂P

/-- The coefficient supplied by the deterministic drift bound. -/
noncomputable def signedSizeGrowthConstant (a b : ℝ) : ℝ := 2+4*|b|+|2-4*a|

/-- A uniform-in-stopping-index Volterra coefficient from the elementary
three-term square bound, L² Doob constant 4 and bracket constant 16. -/
noncomputable def signedSizeVolterraConstant (a b : ℝ) (T : Time) : ℝ :=
  192+3*(T : ℝ)*(signedSizeGrowthConstant a b)^2

lemma signedSizeVolterraConstant_nonneg (a b : ℝ) (T : Time) :
    0 ≤ signedSizeVolterraConstant a b T := by unfold signedSizeVolterraConstant; positivity

/-- Stopped moment control for the Grönwall step of (28). The Volterra
inequality combines the continuous L² maximal inequality, the stopped
bracket expectation and the Cauchy–Schwarz bound on drift energy. -/
structure SignedStoppedSecondMomentControl {Ω : Type} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Filtration Time m) (a b : ℝ)
    (X : Ω → Path E) (A : Set Ω) (n : ℕ) (T : Time) : Prop where
  characteristics : SignedSizeCharacteristics P F a b X
  cutoff_at_zero : MeasurableSet[F 0] A
  initial_integrable : Integrable (fun ω => (1+signedSize (X ω 0))^2) ((P : Measure Ω).restrict A)
  stopped_integrable : ∀ t : Time, Integrable (signedSizeStoppedSupSquare X n t)
    ((P : Measure Ω).restrict A)
  moment_continuous : Continuous (fun t : ℝ =>
    signedSizeStoppedSecondMoment (P : Measure Ω) A X n t.toNNReal)
  volterra : ∀ t : Time, t ≤ T →
    signedSizeStoppedSecondMoment (P : Measure Ω) A X n t ≤
      3*signedSizeInitialSecondMoment (P : Measure Ω) A X +
        signedSizeVolterraConstant a b T *
          timeIntegral (signedSizeStoppedSecondMoment (P : Measure Ω) A X n) t

/-- The original `F₀` event is an ambient measurable event; no filtration change occurs. -/
theorem SignedStoppedSecondMomentControl.cutoff_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    {A : Set Ω} {n : ℕ} {T : Time} (h : SignedStoppedSecondMomentControl P F a b X A n T) :
    MeasurableSet A := F.le 0 A h.cutoff_at_zero

/-- Checked Grönwall endpoint for the precise stopped expectation inequality.
Its constant is independent of the cutoff event, starting state and stopping index. -/
theorem signed_stopped_second_moment_bound {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    {A : Set Ω} {n : ℕ} {T : Time} (h : SignedStoppedSecondMomentControl P F a b X A n T) :
    signedSizeStoppedSecondMoment (P : Measure Ω) A X n T ≤
      (3*Real.exp (signedSizeVolterraConstant a b T*(T : ℝ))) *
        signedSizeInitialSecondMoment (P : Measure Ω) A X := by
  let I := signedSizeInitialSecondMoment (P : Measure Ω) A X
  let u : ℝ → ℝ := fun t => signedSizeStoppedSecondMoment (P : Measure Ω) A X n t.toNNReal
  have hI : 0 ≤ I := integral_nonneg (fun ω => sq_nonneg _)
  have hun (t : ℝ) (_ht : t ∈ Icc 0 (T : ℝ)) : 0 ≤ u t :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hvol (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) :
      u t ≤ 3*I+signedSizeVolterraConstant a b T*∫ s in (0 : ℝ)..t, u s := by
    have hh := h.volterra t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    simpa only [u, I, timeIntegral, Real.coe_toNNReal _ ht.1] using hh
  have hG := le_exp_of_le_const_add_integral h.moment_continuous
    (mul_nonneg (by norm_num) hI) (signedSizeVolterraConstant_nonneg a b T) T.coe_nonneg hun hvol
  have hh := hG (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  simpa only [u, I, Real.toNNReal_coe, mul_assoc, mul_left_comm, mul_comm] using hh

/-- Fatou removes the source amplitude cutoffs. This is the event-weighted
supremum L² conclusion, conditional on the explicitly named stopped controls;
no integrability of the unstopped supremum is assumed. -/
theorem signed_second_moment_lintegral_bound {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    {A : Set Ω} {T : Time}
    (h : ∀ n : ℕ, SignedStoppedSecondMomentControl P F a b X A n T) :
    (∫⁻ ω in A, ENNReal.ofReal ((GLNSpde.prefixNorm T (shiftedSignedSizePath (X ω)))^2)
      ∂(P : Measure Ω)) ≤
      ENNReal.ofReal ((3*Real.exp (signedSizeVolterraConstant a b T*(T : ℝ))) *
        signedSizeInitialSecondMoment (P : Measure Ω) A X) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (signedSizeStoppedSupSquare X n T ω)
  let fLimit : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((GLNSpde.prefixNorm T (shiftedSignedSizePath (X ω)))^2)
  have hlim (ω : Ω) : Tendsto (fun n => f n ω) atTop (𝓝 (fLimit ω)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [signedSizeExit_prefix_eventually_eq (X ω) T] with n hn
    dsimp [f, fLimit, signedSizeStoppedSupSquare]
    rw [hn]
  have hm (n : ℕ) : AEMeasurable (f n) ((P : Measure Ω).restrict A) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((h n).stopped_integrable T).aestronglyMeasurable.aemeasurable
  have hb (n : ℕ) : (∫⁻ ω, f n ω ∂((P : Measure Ω).restrict A)) ≤
      ENNReal.ofReal ((3*Real.exp (signedSizeVolterraConstant a b T*(T : ℝ))) *
        signedSizeInitialSecondMoment (P : Measure Ω) A X) := by
    change (∫⁻ ω, ENNReal.ofReal (signedSizeStoppedSupSquare X n T ω)
      ∂((P : Measure Ω).restrict A)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((h n).stopped_integrable T)
      (ae_of_all _ (fun ω => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (signed_stopped_second_moment_bound (h n))
  calc
    _ = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂((P : Measure Ω).restrict A) :=
      lintegral_congr (fun ω => (hlim ω).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂((P : Measure Ω).restrict A)) atTop :=
      lintegral_liminf_le' hm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hb)

end LaguerrePolyaEvolutions
