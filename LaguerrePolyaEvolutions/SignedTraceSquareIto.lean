module

public import LaguerrePolyaEvolutions.SignedStoppedItoData
public import LaguerrePolyaEvolutions.SignedTraceSquareLocalization
public import LaguerrePolyaEvolutions.SignedSizeDriftResidual

/-! The trace-square and square-mass equations of Lemma 2.4 on the original
weak filtration. Compact size exits make the finite-variation square assembly
applicable without any initial moment assumption. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped NNReal
namespace LaguerrePolyaEvolutions

private theorem finite_stop_apply {Ω V : Type} (Y : Process Ω V) (ρ : Ω → Time)
    (t : Time) (ω : Ω) : stoppedProcess Y (fun p => (ρ p : WithTop Time)) t ω =
      Y (min t (ρ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

private def scalarStop {Ω : Type} (X : Ω → Path E) (n : ℕ) (G : E → ℝ) : Process Ω ℝ :=
  fun t ω => if 0 < signedEvaluationExit X n ω then
    G (X ω (min t (signedEvaluationExit X n ω))) else 0

private theorem scalarStop_bound {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G : E → ℝ} (hG : Continuous G) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ω, ‖scalarStop X n G t ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ω => ?_⟩
  by_cases h : 0 < signedEvaluationExit X n ω
  · simpa only [scalarStop, ite_eq_left h] using
      (hC _ (signedEvaluation_memSublevel X n ω h (min_le_right _ _))).trans (le_max_left C 0)
  · simp only [scalarStop, ite_eq_right h, norm_zero]
    exact le_max_right _ _

private theorem density_bound {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G : E → ℝ} (hG : Continuous G) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ω, ‖signedStoppedDensity X n G t ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ω => ?_⟩
  rw [signedStoppedDensity_apply]
  split_ifs with h
  · exact (hC _ (signedEvaluation_memSublevel X n ω h.1 h.2)).trans (le_max_left _ _)
  · simpa only [norm_zero] using le_max_right C 0

private theorem primitive_bound {Ω : Type} (X : Ω → Path E) (n : ℕ) (G : E → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ t ω, ‖signedStoppedDensity X n G t ω‖ ≤ C) :
    ∀ t ω, ‖primitive (signedStoppedDensity X n G) t ω‖ ≤ C * n := by
  intro t ω
  let r := min t (signedEvaluationExit X n ω)
  have he : primitive (signedStoppedDensity X n G) t ω =
      primitive (signedStoppedDensity X n G) r ω := by
    simp only [primitive_signedStoppedDensity, r, min_assoc, min_self]
  calc
    _ = ‖primitive (signedStoppedDensity X n G) r ω‖ := congrArg norm he
    _ ≤ C * |(r : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => hB x.toNNReal ω)
    _ = C * (r : ℝ) := by rw [sub_zero, abs_of_nonneg r.coe_nonneg]
    _ ≤ C * n := by
      apply mul_le_mul_of_nonneg_left ?_ hC
      exact_mod_cast (min_le_right t (signedEvaluationExit X n ω)).trans
        (amplitudeExit_le (signedSizePath (X ω)) n)

private theorem scalarStop_residual {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (G D : E → ℝ) (t : Time) (ω : Ω) :
    scalarStop X n G t ω - scalarStop X n G 0 ω -
      primitive (signedStoppedDensity X n D) t ω =
    stoppedProcess (fun t ω => G (X ω t) - G (X ω 0) -
      timeIntegral (fun r => D (X ω r)) t)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) t ω := by
  rw [finite_stop_apply, primitive_signedStoppedDensity]
  by_cases h : 0 < signedEvaluationExit X n ω
  · simp only [scalarStop, ite_eq_left h, min_eq_left (show (0 : Time) ≤ _ from bot_le)]
  · have hz : signedEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    simp [scalarStop, hz, timeIntegral]

private theorem primitive_continuous {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G : E → ℝ} (hG : Continuous G) (ω : Ω) :
    Continuous (fun t => primitive (signedStoppedDensity X n G) t ω) := by
  simp_rw [primitive_signedStoppedDensity]
  let p : Path ℝ := ⟨fun t => G (X ω t), hG.comp (X ω).continuous⟩
  exact ((continuous_path_timeIntegral (S := ℝ) (E := ℝ) continuous_id).comp
    ((continuous_const (y := p)).prodMk continuous_id)).comp
      (continuous_id.min continuous_const)

private theorem primitive_sq {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G : E → ℝ} (hG : Continuous G) (t : Time) (ω : Ω) :
    (primitive (signedStoppedDensity X n G) t ω)^2 =
      2 * timeIntegral (fun r => signedStoppedDensity X n G r ω *
        primitive (signedStoppedDensity X n G) r ω) t := by
  by_cases h : 0 < signedEvaluationExit X n ω
  · simpa only [primitive, signedStoppedDensity, ite_eq_left h] using
      timeIntegral_traceCutoffDensity_sq (fun r p => G (X p r)) (signedEvaluationExit X n)
        (fun p => hG.comp (X p).continuous) t ω
  · simp [primitive, signedStoppedDensity, h, timeIntegral]

private theorem residual_stop_bound {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G D : E → ℝ} (hG : Continuous G) (hD : Continuous D) :
    ∃ C : ℝ, ∀ t ω, ‖stoppedProcess (fun t ω => G (X ω t) - G (X ω 0) -
      timeIntegral (fun r => D (X ω r)) t)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) t ω‖ ≤ C := by
  obtain ⟨B, _, hB⟩ := scalarStop_bound X n hG
  obtain ⟨C, hC, hc⟩ := density_bound X n hD
  refine ⟨B + B + C * n, fun t ω => ?_⟩
  rw [← scalarStop_residual]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hB t ω) (hB 0 ω)))
    (primitive_bound X n D hC hc t ω))

private theorem observation_adapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {G : E → ℝ} (hG : Continuous G) : StronglyAdapted F (fun t ω => G (X ω t)) := by
  intro t
  have hx : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 t
  exact (hG.measurable.comp hx).stronglyMeasurable

private theorem integral_continuous {Ω : Type} (X : Ω → Path E)
    {G : E → ℝ} (hG : Continuous G) (ω : Ω) :
    Continuous (fun t => timeIntegral (fun r => G (X ω r)) t) := by
  let p : Path ℝ := ⟨fun t => G (X ω t), hG.comp (X ω).continuous⟩
  exact (continuous_path_timeIntegral (S := ℝ) (E := ℝ) continuous_id).comp
    ((continuous_const (y := p)).prodMk continuous_id)

private theorem primitive_add {Ω : Type} (X : Ω → Path E) (n : ℕ)
    {G H : E → ℝ} (hG : Continuous G) (hH : Continuous H) (t : Time) (ω : Ω) :
    primitive (signedStoppedDensity X n (fun g => G g + H g)) t ω =
      primitive (signedStoppedDensity X n G) t ω + primitive (signedStoppedDensity X n H) t ω := by
  simp only [primitive_signedStoppedDensity, timeIntegral]
  exact intervalIntegral.integral_add
    ((hG.comp (X ω).continuous).comp continuous_real_toNNReal |>.intervalIntegrable _ _)
    ((hH.comp (X ω).continuous).comp continuous_real_toNNReal |>.intervalIntegrable _ _)

/-- Each canonical size stop makes the original trace-square residual a true
martingale. Samples whose size exit is zero have identically zero residual. -/
theorem signedGammaSquareResidual_stoppedMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    Martingale (stoppedProcess (signedGammaSquareResidual a b X)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time))) F (P : Measure Ω) := by
  let σ (ω : Ω) : WithTop Time := signedEvaluationExit X n ω
  let N := signedGammaResidual a b X
  let V : Process Ω ℝ := fun t ω => timeIntegral (fun r => 2 * signedDelta (X ω r)) t
  let M := stoppedProcess N σ
  let W := stoppedProcess V σ
  let Y := scalarStop X n signedGamma
  let d := signedStoppedDensity X n (signedGammaDrift a b)
  let q := signedStoppedDensity X n (fun g => 2 * signedDelta g)
  have hd := continuous_signedGammaDrift a b
  have hq : Continuous (fun g : E => 2 * signedDelta g) := continuous_signedDelta.const_mul 2
  have hNa : StronglyAdapted F N := coordinateResidual_stronglyAdapted hX.2.2.1
    signedGamma (signedGammaDrift a b) continuous_signedGamma hd
  have hNc := continuous_signedGammaResidual a b X
  have hVa : StronglyAdapted F V := stronglyAdapted_timeIntegral_of_progressive
    ((observation_adapted hX hq).isStronglyProgressive_of_continuous
      (fun ω => hq.comp (X ω).continuous))
  have hVc (ω : Ω) : Continuous (fun t => V t ω) := integral_continuous X hq ω
  have hQa : StronglyAdapted F (fun t ω => N t ω ^ 2 - V t ω) :=
    fun t => ((hNa t).pow 2).sub (hVa t)
  have hQc (ω : Ω) : Continuous (fun t => N t ω ^ 2 - V t ω) := (hNc ω).pow 2 |>.sub (hVc ω)
  obtain ⟨C, hC⟩ := residual_stop_bound X n continuous_signedGamma hd
  have hMb (t : Time) (ω : Ω) : ‖M t ω‖ ≤ C := hC t ω
  have hM : Martingale M F (P : Measure Ω) :=
    martingale_stoppedLocal_of_uniformBound hNa hNc (signedGammaResidual_isLocalMartingale hX)
      (isStoppingTime_signedEvaluationExit hX n) C (fun ω t ht => by
        have he : M t ω = N t ω := by
          rw [show M = stoppedProcess N (fun ω => (signedEvaluationExit X n ω : WithTop Time)) from rfl,
            finite_stop_apply, min_eq_left (WithTop.coe_le_coe.mp ht)]
        simpa only [he] using hMb t ω)
  obtain ⟨D, hD, hDb⟩ := density_bound X n hq
  have hW (t : Time) (ω : Ω) : W t ω = primitive q t ω := by
    rw [show W = stoppedProcess V (fun ω => (signedEvaluationExit X n ω : WithTop Time)) from rfl,
      finite_stop_apply, primitive_signedStoppedDensity]
  have hWb (t : Time) (ω : Ω) : ‖W t ω‖ ≤ D * n := by
    rw [hW]
    exact primitive_bound X n _ hD hDb t ω
  have hQb (t : Time) (ω : Ω) : ‖M t ω ^ 2 - W t ω‖ ≤ (max C 0)^2 + D*n := by
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (hWb t ω)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hMb t ω).trans (le_max_left _ _)) 2
  have hSq : Martingale (fun t ω => M t ω ^ 2 - W t ω) F (P : Measure Ω) := by
    have h := martingale_stoppedLocal_of_uniformBound hQa hQc
      (signedGammaResidual_sq_compensated_isLocalMartingale hX)
      (isStoppingTime_signedEvaluationExit hX n) ((max C 0)^2 + D*n) (fun ω t ht => by
        have he : min t (signedEvaluationExit X n ω) = t := min_eq_left (WithTop.coe_le_coe.mp ht)
        simpa only [M, W, σ, finite_stop_apply, he] using hQb t ω)
    exact h
  obtain ⟨B, hB, hBb⟩ := density_bound X n hd
  obtain ⟨Z, _, hZb⟩ := scalarStop_bound X n continuous_signedGamma
  have hZ : StronglyMeasurable[F 0] (Y 0) := by
    have hA := signedEvaluationExit_pos_measurable hX n
    have hobs := observation_adapted hX continuous_signedGamma 0
    let : MeasurableSpace Ω := F 0
    have he : Y 0 = fun ω => if 0 < signedEvaluationExit X n ω then signedGamma (X ω 0) else 0 := by
      funext ω
      simp only [Y, scalarStop, zero_min]
    rw [he]
    exact (Measurable.ite hA hobs.measurable measurable_const).stronglyMeasurable
  have hMc (ω : Ω) : Continuous (fun t => M t ω) := by
    change Continuous (fun t => stoppedProcess N (fun ω => (signedEvaluationExit X n ω : WithTop Time)) t ω)
    simp_rw [finite_stop_apply]
    exact (hNc ω).comp (continuous_id.min continuous_const)
  have hdecomp (t : Time) (ω : Ω) : Y t ω = Y 0 ω + M t ω + timeIntegral (fun r => d r ω) t := by
    have he := scalarStop_residual X n signedGamma (signedGammaDrift a b) t ω
    change Y t ω - Y 0 ω - primitive d t ω = M t ω at he
    change Y t ω = Y 0 ω + M t ω + primitive d t ω
    linarith
  have hs := martingale_squareCompensator_of_finiteVariation hM hSq
    (signedStoppedDensity_progressive hX n hd) hMc hZ hB hBb hMb (fun ω => hZb 0 ω)
    (primitive_continuous X n hd) hdecomp (primitive_sq X n hd)
  have hprod : (fun r ω => 2 * d r ω * Y r ω) =
      signedStoppedDensity X n (fun g => 2 * signedGammaDrift a b g * signedGamma g) := by
    funext r ω
    by_cases hp : 0 < signedEvaluationExit X n ω
    · by_cases ht : r ≤ signedEvaluationExit X n ω
      · simp [d, Y, signedStoppedDensity, traceCutoffDensity, scalarStop, hp, ht]
      · simp [d, signedStoppedDensity, traceCutoffDensity, hp, ht]
    · simp [d, signedStoppedDensity, hp]
  have hsplit (t : Time) (ω : Ω) :
      primitive (signedStoppedDensity X n (signedGammaSquareDrift a b)) t ω =
        timeIntegral (fun r => 2 * d r ω * Y r ω) t + W t ω := by
    rw [hW]
    have hc : signedGammaSquareDrift a b = fun g =>
        2 * signedGammaDrift a b g * signedGamma g + 2 * signedDelta g := by
      funext g
      unfold signedGammaSquareDrift signedGammaDrift
      ring
    rw [hc, primitive_add X n (G := fun g => 2 * signedGammaDrift a b g * signedGamma g)
      (H := fun g => 2 * signedDelta g) ((hd.const_mul 2).mul continuous_signedGamma) hq]
    congr 1
    exact congrArg (fun f : Process Ω ℝ => primitive f t ω) hprod.symm
  convert hs using 1
  funext t ω
  have he := scalarStop_residual X n (fun g => signedGamma g ^ 2) (signedGammaSquareDrift a b) t ω
  have hy (r : Time) : scalarStop X n (fun g => signedGamma g ^ 2) r ω = Y r ω ^ 2 := by
    by_cases hp : 0 < signedEvaluationExit X n ω <;> simp [scalarStop, Y, hp]
  rw [hy, hy, hsplit] at he
  change signedGammaSquareResidual a b X (min t (signedEvaluationExit X n ω)) ω = _
  rw [finite_stop_apply] at he
  change Y t ω ^ 2 - Y 0 ω ^ 2 - (_ + W t ω) = signedGammaSquareResidual a b X _ ω at he
  linarith

/-- The trace-square martingale obtained from (25), localized by canonical
size exits on the weak solution's original filtration. -/
theorem signedGammaSquareResidual_isLocalMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (signedGammaSquareResidual a b X) := by
  refine ⟨fun n ω => signedEvaluationExit X n ω, isStoppingTime_signedEvaluationExit hX,
    ae_of_all _ (fun ω => ?_), signedGammaSquareResidual_stoppedMartingale hX⟩
  obtain ⟨hmono, hEx⟩ := signedEvaluationExit_exhausts X ω
  exact ⟨fun i j hij => WithTop.coe_le_coe.mpr (hmono hij), fun k =>
    (hEx k).mono (fun _ hn => WithTop.coe_le_coe.mpr hn)⟩

/-- The square-mass drift in (26) follows by subtracting the
second spectral jet equation, on the same original filtration. -/
theorem signedDeltaResidual_isLocalMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (signedDeltaResidual a b X) :=
  signedDeltaResidual_isLocalMartingale_of_square hX (signedGammaSquareResidual_isLocalMartingale hX)

/-- The size drift residual in (26), with
`R = Γ² + Δ` and drift `2 + 4bΓ + (2−4a)R`, is a local martingale on the
original filtration, with no additional moment assumptions. -/
theorem signedSizeResidual_isLocalMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) :
    isLocalMartingale (P : Measure Ω) F (signedSizeResidual a b X) :=
  signedSizeResidual_isLocalMartingale_of_traceSquare hX (signedGammaSquareResidual_isLocalMartingale hX)

end LaguerrePolyaEvolutions
