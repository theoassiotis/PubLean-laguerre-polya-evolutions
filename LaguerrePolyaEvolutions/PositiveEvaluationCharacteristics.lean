module

public import LaguerrePolyaEvolutions.AveragedDuality
public import LaguerrePolyaEvolutions.CauchyMartingale
public import LaguerrePolyaEvolutions.CompensatedIncrements
public import LaguerrePolyaEvolutions.ProductProbes
public import LaguerrePolyaEvolutions.StateCompactness

/-! The real finite evaluation characteristics of the positive problem.
The tests at negative real spectral arguments come from its original complex
martingale problem, including its off-diagonal covariations. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Interval Topology BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

theorem positive_eval_conj (g : EPlus) (z : ℂ) : g.1.1 (conj z) = conj (g.1.1 z) := by
  have hinv : Function.LeftInverse (conj : ℂ →+* ℂ) (conj : ℂ →+* ℂ) := starRingEnd_self_apply
  have h := Function.LeftInverse.map_tprod (fun i => 1 - z * (positiveRoot g i : ℂ))
    (L := SummationFilter.unconditional ℕ) Complex.continuous_conj Complex.continuous_conj hinv
  simp only [map_sub, map_mul, map_one, Complex.conj_ofReal] at h
  simp only [positive_eval, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, h]

theorem positiveDrift_conj (θ : ℝ) (κ : PositiveBranch) (g : EPlus) (z : ℂ) :
    positiveDrift θ κ g.1.1 (conj z) = conj (positiveDrift θ κ g.1.1 z) := by
  have hg (w : ℂ) := positive_eval_conj g w
  have hd := deriv_conj_of_real_type hg
  have hd₂ := deriv_conj_of_real_type hd
  have hκ : conj κ.kappa = κ.kappa := by cases κ <;> simp [PositiveBranch.kappa]
  simp only [positiveDrift, glDrift, deriv₂, hg, hd, hd₂, map_sub, map_mul,
    map_pow, map_ofNat, map_div₀, Complex.conj_ofReal, hκ]

theorem positiveResidual_conj {Ω : Type} {X : Ω → Path EPlus}
    (θ : ℝ) (κ : PositiveBranch) (z : ℂ) (t : Time) (ω : Ω) :
    residual Subtype.val (positiveDrift θ κ) X (conj z) t ω =
      conj (residual Subtype.val (positiveDrift θ κ) X z t ω) := by
  unfold residual timeIntegral
  simp only [positive_eval_conj, positiveDrift_conj, map_sub]
  congr 1
  have hcontinuous : Continuous (fun r : ℝ => positiveDrift θ κ (X ω r.toNNReal).1.1 z) := by
    simp_rw [← positiveEntireDrift_apply]
    exact (continuous_eval_const z).comp (continuous_subtype_val.comp
      ((positiveEntireDrift θ κ).continuous.comp
        (continuous_subtype_val.comp ((X ω).continuous.comp continuous_real_toNNReal))))
  exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (hcontinuous.intervalIntegrable (μ := volume) 0 (t : ℝ))

theorem positiveResidual_negReal_im {Ω : Type} {X : Ω → Path EPlus}
    (θ : ℝ) (κ : PositiveBranch) (s : ℝ) (t : Time) (ω : Ω) :
    (residual Subtype.val (positiveDrift θ κ) X (-s : ℂ) t ω).im = 0 := by
  have h := positiveResidual_conj (X := X) θ κ (-s : ℂ) t ω
  simp only [map_neg, Complex.conj_ofReal] at h
  have he := congrArg Complex.im h
  simp only [Complex.conj_im] at he
  linarith

noncomputable def positiveEvaluationResidual {Ω : Type} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (s : ℝ) : Process Ω ℝ :=
  fun t ω => (residual Subtype.val (positiveDrift θ κ) X (-s : ℂ) t ω).re

noncomputable def positiveEvaluationBracket {Ω : Type} (X : Ω → Path EPlus) (s u : ℝ) :
    Process Ω ℝ := fun t ω => (timeIntegral (fun r => Q (X ω r).1 (-s : ℂ) (-u : ℂ)) t).re

theorem positiveEvaluationBracket_compensatedLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (s u : ℝ) :
    isLocalMartingale (P : Measure Ω) F (fun t =>
      positiveEvaluationResidual θ κ X s t * positiveEvaluationResidual θ κ X u t -
        positiveEvaluationBracket X s u t) := by
  have h := (hX.2.2.2.2 (-s : ℂ) (-u : ℂ)).1
  simp_rw [Complex.sub_re, Complex.mul_re, positiveResidual_negReal_im, zero_mul, sub_zero] at h
  exact h

private theorem continuous_positiveDrift_eval (θ : ℝ) (κ : PositiveBranch) (z : ℂ) :
    Continuous (fun g : EPlus => positiveDrift θ κ g.1.1 z) := by
  simp_rw [← positiveEntireDrift_apply]
  exact (continuous_eval_const z).comp (continuous_subtype_val.comp
    ((positiveEntireDrift θ κ).continuous.comp continuous_subtype_val))

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_Q_positive_eval (z w : ℂ) : Continuous (fun g : EPlus => Q g.1 z w) := by
  have hv : Continuous (fun g : EPlus => (g.1, z, w)) := continuous_subtype_val.prodMk continuous_const
  exact continuous_covariationDensity_entire.comp hv

theorem positiveEvaluationResidual_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (s : ℝ) : StronglyAdapted F (positiveEvaluationResidual θ κ X s) := by
  intro t
  have hH : Continuous (fun g : EPlus => g.1.1 (-s : ℂ)) :=
    (continuous_eval_const (-s : ℂ)).comp (continuous_subtype_val.comp continuous_subtype_val)
  have ha (r : Time) : Measurable[F r] (fun ω => X ω r) := by
    rw [BorelSpace.measurable_eq (α := EPlus)]
    exact hX.2.2.1 r
  exact Complex.continuous_re.comp_stronglyMeasurable
    (stronglyAdapted_probeResidual (X := X) ha hH (continuous_positiveDrift_eval θ κ (-s : ℂ)) t)

theorem positiveEvaluationBracket_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (s u : ℝ) : StronglyAdapted F (positiveEvaluationBracket X s u) := by
  intro t
  have ha (r : Time) : Measurable[F r] (fun ω => X ω r) := by
    rw [BorelSpace.measurable_eq (α := EPlus)]
    exact hX.2.2.1 r
  have hp : @Measurable Ω (Path EPlus) (F t) (pathFiltration t) X :=
    measurable_iff_comap_le.mpr (pathFiltration_comap_le F X ha t)
  exact (Complex.continuous_re.measurable.comp
    ((pathFiltration_measurable_timeIntegral (continuous_Q_positive_eval (-s : ℂ) (-u : ℂ)) t).comp hp)).stronglyMeasurable

theorem positiveEvaluationResidual_continuous {Ω : Type} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (s : ℝ) (ω : Ω) : Continuous (fun t => positiveEvaluationResidual θ κ X s t ω) := by
  have hH : Continuous (fun g : EPlus => g.1.1 (-s : ℂ)) :=
    (continuous_eval_const (-s : ℂ)).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hIntegrand : Continuous (fun r : ℝ => positiveDrift θ κ (X ω r.toNNReal).1.1 (-s : ℂ)) :=
    (continuous_positiveDrift_eval θ κ (-s : ℂ)).comp ((X ω).continuous.comp continuous_real_toNNReal)
  have hPrimitive : Continuous (fun t : Time =>
      timeIntegral (fun r => positiveDrift θ κ (X ω r).1.1 (-s : ℂ)) t) := by
    unfold timeIntegral
    exact (intervalIntegral.continuous_primitive
      (fun a b => hIntegrand.intervalIntegrable a b) 0).comp NNReal.continuous_coe
  exact Complex.continuous_re.comp (((hH.comp (X ω).continuous).sub continuous_const).sub hPrimitive)

set_option backward.isDefEq.respectTransparency false in
theorem positiveEvaluationBracket_continuous {Ω : Type} (X : Ω → Path EPlus) (s u : ℝ) (ω : Ω) :
    Continuous (fun t => positiveEvaluationBracket X s u t ω) := by
  let G (g : EPlus) := Q g.1 (-s : ℂ) (-u : ℂ)
  have hG : Continuous G := continuous_Q_positive_eval (-s : ℂ) (-u : ℂ)
  let f (r : ℝ) := G (X ω r.toNNReal)
  have hf : Continuous f := hG.comp ((X ω).continuous.comp continuous_real_toNNReal)
  have hi : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t, f r) :=
    intervalIntegral.continuous_primitive (fun s t => hf.intervalIntegrable s t) 0
  exact Complex.continuous_re.comp (hi.comp NNReal.continuous_coe)

private noncomputable def positiveGammaPath {Ω : Type} (X : Ω → Path EPlus) (ω : Ω) : Path ℝ :=
  ⟨fun t => positiveGamma (X ω t), continuous_positiveGamma.comp (X ω).continuous⟩

/-- One common sequence for any finite set of positive evaluation arguments.
It is controlled by the canonical compact sublevels in (13). -/
noncomputable def positiveEvaluationExit {Ω : Type} (X : Ω → Path EPlus) (n : ℕ) (ω : Ω) : Time :=
  amplitudeExit ⟨fun t => positiveGamma (X ω t), continuous_positiveGamma.comp (X ω).continuous⟩ n

theorem positiveEvaluationExit_exhausts {Ω : Type} (X : Ω → Path EPlus) (ω : Ω) :
    Monotone (fun n => positiveEvaluationExit X n ω) ∧
      ∀ T : Time, ∀ᶠ n in atTop, T ≤ positiveEvaluationExit X n ω :=
  ⟨amplitudeExit_mono (positiveGammaPath X ω), amplitudeExit_eventually_ge (positiveGammaPath X ω)⟩

theorem isStoppingTime_positiveEvaluationExit {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n : ℕ) : IsStoppingTime F (fun ω => (positiveEvaluationExit X n ω : WithTop Time)) := by
  apply isStoppingTime_amplitudeExit (positiveGammaPath X) _ n
  intro t
  have ha : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := EPlus)]
    exact hX.2.2.1 t
  exact continuous_positiveGamma.measurable.comp ha

private theorem positiveEvaluation_memSublevel {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (ω : Ω) (hpos : 0 < positiveEvaluationExit X n ω) {t : Time}
    (ht : t ≤ positiveEvaluationExit X n ω) : X ω t ∈ {g : EPlus | positiveGamma g ≤ n} := by
  exact (le_abs_self _).trans (amplitudeExit_through (positiveGammaPath X ω) n hpos ht)

private theorem norm_positiveEvaluation_timeIntegral_le {Ω : Type} (X : Ω → Path EPlus) (n : ℕ)
    (G : EPlus → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ x ∈ {g : EPlus | positiveGamma g ≤ n}, ‖G x‖ ≤ C)
    (ω : Ω) (hpos : 0 < positiveEvaluationExit X n ω) {t : Time}
    (ht : t ≤ positiveEvaluationExit X n ω) :
    ‖timeIntegral (fun r => G (X ω r)) t‖ ≤ C * n := by
  calc
    _ ≤ C * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      exact hG _ (positiveEvaluation_memSublevel X n ω hpos
        ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
    _ = C * (t : ℝ) := by rw [sub_zero, abs_of_nonneg t.coe_nonneg]
    _ ≤ C * n := by
      apply mul_le_mul_of_nonneg_left ?_ hC
      exact_mod_cast ht.trans (amplitudeExit_le (positiveGammaPath X ω) n)

private theorem positiveEvaluationResidual_bounded_beforeExit {Ω : Type} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (s : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ positiveEvaluationExit X n ω →
        ‖positiveEvaluationResidual θ κ X s t ω‖ ≤ C := by
  let H (g : EPlus) := g.1.1 (-s : ℂ)
  let G (g : EPlus) := positiveDrift θ κ g.1.1 (-s : ℂ)
  have hH : Continuous H :=
    (continuous_eval_const (-s : ℂ)).comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨C₁, hC₁⟩ := (isCompact_positiveGammaSublevel n).exists_bound_of_continuousOn hH.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_positiveGammaSublevel n).exists_bound_of_continuousOn
    (continuous_positiveDrift_eval θ κ (-s : ℂ)).continuousOn
  refine ⟨2 * max C₁ 0 + max C₂ 0 * n, by positivity, ?_⟩
  intro ω t ht
  by_cases hpos : 0 < positiveEvaluationExit X n ω
  · have ht₀ : X ω 0 ∈ {g : EPlus | positiveGamma g ≤ n} :=
      positiveEvaluation_memSublevel X n ω hpos bot_le
    have htt := positiveEvaluation_memSublevel X n ω hpos ht
    have hi := norm_positiveEvaluation_timeIntegral_le X n G (max C₂ 0) (le_max_right _ _)
      (fun x hx => (hC₂ x hx).trans (le_max_left _ _)) ω hpos ht
    change ‖(H (X ω t) - H (X ω 0) - timeIntegral (fun r => G (X ω r)) t).re‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    calc
      _ ≤ (‖H (X ω t)‖ + ‖H (X ω 0)‖) + max C₂ 0 * n :=
        add_le_add (norm_sub_le _ _) hi
      _ ≤ _ := by linarith [(hC₁ _ htt).trans (le_max_left C₁ 0), (hC₁ _ ht₀).trans (le_max_left C₁ 0)]
  · have hz : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simpa [hz, positiveEvaluationResidual, residual, timeIntegral] using
      (show 0 ≤ 2 * max C₁ 0 + max C₂ 0 * (n : ℝ) by positivity)

private theorem positiveEvaluationBracket_bounded_beforeExit {Ω : Type} (X : Ω → Path EPlus)
    (s u : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ positiveEvaluationExit X n ω → ‖positiveEvaluationBracket X s u t ω‖ ≤ C := by
  let G (g : EPlus) := Q g.1 (-s : ℂ) (-u : ℂ)
  have hg : Continuous G := continuous_Q_positive_eval (-s : ℂ) (-u : ℂ)
  obtain ⟨C, hC⟩ := (isCompact_positiveGammaSublevel n).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0 * n, by positivity, ?_⟩
  intro ω t ht
  by_cases hpos : 0 < positiveEvaluationExit X n ω
  · rw [positiveEvaluationBracket, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (norm_positiveEvaluation_timeIntegral_le X n G _ (le_max_right _ _)
        (fun x hx => (hC x hx).trans (le_max_left _ _)) ω hpos ht)
  · have hz : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simpa [hz, positiveEvaluationBracket, timeIntegral] using
      (show 0 ≤ max C 0 * (n : ℝ) by positivity)

/-- Canonical compact stopping turns every real evaluation residual into a true
martingale on the original filtration. -/
theorem positiveEvaluationResidual_stoppedMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (s : ℝ) (n : ℕ) : Martingale
      (stoppedProcess (positiveEvaluationResidual θ κ X s) (fun ω => (positiveEvaluationExit X n ω : WithTop Time)))
      F (P : Measure Ω) := by
  obtain ⟨C, _, hC⟩ := positiveEvaluationResidual_bounded_beforeExit θ κ X s n
  exact martingale_stoppedLocal_of_uniformBound (positiveEvaluationResidual_stronglyAdapted hX s)
    (positiveEvaluationResidual_continuous θ κ X s) (hX.2.2.2.1 (-s : ℂ)).2.1
    (isStoppingTime_positiveEvaluationExit hX n) C (fun ω t ht => hC ω t (WithTop.coe_le_coe.mp ht))

/-- Every real cross compensator is a true martingale under the same stop.
In particular no filtration change or stop depending on the spectral pair is needed. -/
theorem positiveEvaluationBracket_stoppedCompensatedMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path EPlus}
    {θ : ℝ} {κ : PositiveBranch} (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (s u : ℝ) (n : ℕ) : Martingale (stoppedProcess (fun t =>
      positiveEvaluationResidual θ κ X s t * positiveEvaluationResidual θ κ X u t -
      positiveEvaluationBracket X s u t) (fun ω => (positiveEvaluationExit X n ω : WithTop Time)))
      F (P : Measure Ω) := by
  obtain ⟨C, hC, hCb⟩ := positiveEvaluationResidual_bounded_beforeExit θ κ X s n
  obtain ⟨D, _, hDb⟩ := positiveEvaluationResidual_bounded_beforeExit θ κ X u n
  obtain ⟨B, _, hBb⟩ := positiveEvaluationBracket_bounded_beforeExit X s u n
  refine martingale_stoppedLocal_of_uniformBound ?_ ?_ (positiveEvaluationBracket_compensatedLocalMartingale hX s u)
    (isStoppingTime_positiveEvaluationExit hX n) (C * D + B) ?_
  · intro t
    exact (((positiveEvaluationResidual_stronglyAdapted hX s) t).mul
      ((positiveEvaluationResidual_stronglyAdapted hX u) t)).sub ((positiveEvaluationBracket_stronglyAdapted hX s u) t)
  · intro ω
    exact ((positiveEvaluationResidual_continuous θ κ X s ω).mul
      (positiveEvaluationResidual_continuous θ κ X u ω)).sub (positiveEvaluationBracket_continuous X s u ω)
  · intro ω t ht
    have h := WithTop.coe_le_coe.mp ht
    simp only [Pi.sub_apply, Pi.mul_apply]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul (hCb ω t h) (hDb ω t h) (norm_nonneg _) hC)
      (hBb ω t h))

end LaguerrePolyaEvolutions
