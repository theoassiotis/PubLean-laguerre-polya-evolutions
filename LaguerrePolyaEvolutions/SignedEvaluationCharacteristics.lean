module

public import LaguerrePolyaEvolutions.CauchyMartingale
public import LaguerrePolyaEvolutions.SignedMomentEstimate
public import GLNSpde.Stochastic.ComplexCompensator

/-! Real coordinates of the signed evaluation martingale problem, with the
common compact stopping of the canonical signed size. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Interval NNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- The real linear combinations of the bilinear and conjugate-paired products.
The flag convention is `false` for real and `true` for imaginary. -/
private noncomputable def crossProjection (p q : Bool) : (ℂ × ℂ) →L[ℝ] ℝ :=
  let R₁ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let R₂ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let I₁ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let I₂ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  (2 : ℝ)⁻¹ • match p, q with
    | false, false => R₁ + R₂
    | false, true => I₁ - I₂
    | true, false => I₁ + I₂
    | true, true => R₂ - R₁

private theorem crossProjection_mul (p q : Bool) (x y : ℂ) :
    crossProjection p q (x * y, x * conj y) = complexProjection p x * complexProjection q y := by
  cases p <;> cases q <;> simp [crossProjection, complexProjection, Complex.mul_re, Complex.mul_im]
    <;> ring

/-- One real coordinate of the signed entire state at a spectral argument. -/
noncomputable def signedEvaluationValue (g : E) (z : ℂ) (q : Bool) : ℝ :=
  complexProjection q (g.1.1 z)

/-- The corresponding real drift coefficient in (7). -/
noncomputable def signedEvaluationDrift (a b : ℝ) (g : E) (z : ℂ) (q : Bool) : ℝ :=
  complexProjection q (signedDrift a b g.1.1 z)

/-- `false` selects the real part and `true` the imaginary part of the signed
complex evaluation residual. -/
noncomputable def signedEvaluationResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z : ℂ) (q : Bool) : Process Ω ℝ :=
  fun t ω => complexProjection q (residual Subtype.val (signedDrift a b) X z t ω)

/-- The real cross-bracket density of two signed evaluation coordinates. -/
@[no_expose] noncomputable def signedEvaluationBracketDensity (g : E) (z w : ℂ)
    (p q : Bool) : ℝ :=
  crossProjection p q (QHP g.1 z w, QHP g.1 z (conj w))

@[simp] theorem signedEvaluationBracketDensity_re_re (g : E) (z w : ℂ) :
    signedEvaluationBracketDensity g z w false false =
      ((QHP g.1 z w).re + (QHP g.1 z (conj w)).re) / 2 := by
  simp [signedEvaluationBracketDensity, crossProjection]
  ring

@[simp] theorem signedEvaluationBracketDensity_re_im (g : E) (z w : ℂ) :
    signedEvaluationBracketDensity g z w false true =
      ((QHP g.1 z w).im - (QHP g.1 z (conj w)).im) / 2 := by
  simp [signedEvaluationBracketDensity, crossProjection]
  ring

@[simp] theorem signedEvaluationBracketDensity_im_re (g : E) (z w : ℂ) :
    signedEvaluationBracketDensity g z w true false =
      ((QHP g.1 z w).im + (QHP g.1 z (conj w)).im) / 2 := by
  simp [signedEvaluationBracketDensity, crossProjection]
  ring

@[simp] theorem signedEvaluationBracketDensity_im_im (g : E) (z w : ℂ) :
    signedEvaluationBracketDensity g z w true true =
      ((QHP g.1 z (conj w)).re - (QHP g.1 z w).re) / 2 := by
  simp [signedEvaluationBracketDensity, crossProjection]
  ring

/-- The compensating time primitive for a real pair of evaluation coordinates. -/
noncomputable def signedEvaluationBracket {Ω : Type} (X : Ω → Path E) (z w : ℂ)
    (p q : Bool) : Process Ω ℝ :=
  fun t ω => timeIntegral (fun r => signedEvaluationBracketDensity (X ω r) z w p q) t

private theorem continuous_signedEvaluation_complex (z : ℂ) :
    Continuous (fun g : E => g.1.1 z) :=
  (continuous_eval_const z).comp (continuous_subtype_val.comp continuous_subtype_val)

private theorem continuous_signedDrift_complex (a b : ℝ) (z : ℂ) :
    Continuous (fun g : E => signedDrift a b g.1.1 z) := by
  simp_rw [← signedEntireDrift_apply]
  exact (continuous_eval_const z).comp (continuous_subtype_val.comp
    ((signedEntireDrift a b).continuous.comp continuous_subtype_val))

private theorem continuous_signedBracket_complex (z w : ℂ) :
    Continuous (fun g : E => QHP g.1 z w) := by
  have he : Continuous (fun g : E => (g.1, z, w)) :=
    continuous_subtype_val.prodMk continuous_const
  exact (continuous_covariationDensity_entire.comp he).const_mul 2

theorem continuous_signedEvaluationValue (z : ℂ) (q : Bool) :
    Continuous (fun g : E => signedEvaluationValue g z q) :=
  (complexProjection q).continuous.comp (continuous_signedEvaluation_complex z)

theorem continuous_signedEvaluationDrift (a b : ℝ) (z : ℂ) (q : Bool) :
    Continuous (fun g : E => signedEvaluationDrift a b g z q) :=
  (complexProjection q).continuous.comp (continuous_signedDrift_complex a b z)

theorem continuous_signedEvaluationBracketDensity (z w : ℂ) (p q : Bool) :
    Continuous (fun g : E => signedEvaluationBracketDensity g z w p q) :=
  (crossProjection p q).continuous.comp ((continuous_signedBracket_complex z w).prodMk
    (continuous_signedBracket_complex z (conj w)))

private theorem timeIntegral_linear {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (L : A →L[ℝ] B) {f : Time → A} (hf : Continuous f) (t : Time) :
    L (timeIntegral f t) = timeIntegral (fun r => L (f r)) t :=
  (L.intervalIntegral_comp_comm
    ((hf.comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ))).symm

/-- The real residual has exactly the real state and real drift decomposition. -/
theorem signedEvaluationResidual_eq {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z : ℂ) (q : Bool) (t : Time) (ω : Ω) :
    signedEvaluationResidual a b X z q t ω =
      signedEvaluationValue (X ω t) z q - signedEvaluationValue (X ω 0) z q -
        timeIntegral (fun r => signedEvaluationDrift a b (X ω r) z q) t := by
  simp only [signedEvaluationResidual, signedEvaluationValue, signedEvaluationDrift, residual, map_sub]
  rw [timeIntegral_linear (complexProjection q) (f := fun r => signedDrift a b (X ω r).1.1 z)
    ((continuous_signedDrift_complex a b z).comp (X ω).continuous) t]

private theorem timeIntegral_pair {f g : Time → ℂ} (hf : Continuous f) (hg : Continuous g) (t : Time) :
    timeIntegral (fun r => (f r, g r)) t = (timeIntegral f t, timeIntegral g t) := by
  apply Prod.ext
  · exact timeIntegral_linear (ContinuousLinearMap.fst ℝ ℂ ℂ) (hf.prodMk hg) t
  · exact timeIntegral_linear (ContinuousLinearMap.snd ℝ ℂ ℂ) (hf.prodMk hg) t

private theorem signedEvaluationBracket_eq {Ω : Type} (X : Ω → Path E) (z w : ℂ)
    (p q : Bool) (t : Time) (ω : Ω) :
    signedEvaluationBracket X z w p q t ω =
      crossProjection p q (timeIntegral (fun r => QHP (X ω r).1 z w) t,
        timeIntegral (fun r => QHP (X ω r).1 z (conj w)) t) := by
  let f (r : Time) := QHP (X ω r).1 z w
  let g (r : Time) := QHP (X ω r).1 z (conj w)
  have hf : Continuous f := (continuous_signedBracket_complex z w).comp (X ω).continuous
  have hg : Continuous g := (continuous_signedBracket_complex z (conj w)).comp (X ω).continuous
  change timeIntegral (fun r => crossProjection p q (f r, g r)) t = _
  rw [← timeIntegral_linear (crossProjection p q) (hf.prodMk hg) t, timeIntegral_pair hf hg]

private noncomputable def signedComplexCompensation {Ω : Type} (a b : ℝ)
    (X : Ω → Path E) (z w : ℂ) : Process Ω ℂ :=
  fun t ω => residual Subtype.val (signedDrift a b) X z t ω *
    residual Subtype.val (signedDrift a b) X w t ω -
      timeIntegral (fun r => QHP (X ω r).1 z w) t

private theorem signedEvaluationCompensation_eq {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z w : ℂ) (p q : Bool) (t : Time) (ω : Ω) :
    signedEvaluationResidual a b X z p t ω * signedEvaluationResidual a b X w q t ω -
        signedEvaluationBracket X z w p q t ω =
      crossProjection p q (signedComplexCompensation a b X z w t ω,
        signedComplexCompensation a b X z (conj w) t ω) := by
  simp only [signedEvaluationResidual, signedEvaluationBracket_eq, ← crossProjection_mul,
    ← map_sub, signedComplexCompensation, signedResidual_conj]
  rfl

private theorem signedComplexResidual_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z : ℂ) :
    StronglyAdapted F (residual Subtype.val (signedDrift a b) X z) := by
  intro t
  apply Measurable.stronglyMeasurable
  change Measurable[F t] (fun ω => residual Subtype.val (signedDrift a b) X z t ω)
  simp only [residual]
  simpa only [entireResidualPath_eval, signedEntireDrift_apply, ContinuousMap.coe_mk] using
    measurable_entireResidualPath_eval (F := F) X hX.2.2.1 ⟨Subtype.val, continuous_subtype_val⟩
      (signedEntireDrift a b) z t

private theorem continuous_timeIntegral_state {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Path E) {G : E → V} (hG : Continuous G) :
    Continuous (fun t => timeIntegral (fun r => G (p r)) t) := by
  let f (r : ℝ) := G (p r.toNNReal)
  have hf : Continuous f := hG.comp (p.continuous.comp continuous_real_toNNReal)
  have hI : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t, f r) :=
    intervalIntegral.continuous_primitive (fun s t => hf.intervalIntegrable s t) 0
  exact hI.comp NNReal.continuous_coe

private theorem signedComplexResidual_continuous {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z : ℂ) (ω : Ω) : Continuous (fun t => residual Subtype.val (signedDrift a b) X z t ω) :=
  (((continuous_signedEvaluation_complex z).comp (X ω).continuous).sub continuous_const).sub
    (continuous_timeIntegral_state (X ω) (continuous_signedDrift_complex a b z))

theorem signedEvaluationResidual_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z : ℂ) (q : Bool) :
    StronglyAdapted F (signedEvaluationResidual a b X z q) :=
  fun t => (complexProjection q).continuous.comp_stronglyMeasurable
    (signedComplexResidual_stronglyAdapted hX z t)

theorem signedEvaluationResidual_continuous {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z : ℂ) (q : Bool) (ω : Ω) : Continuous (fun t => signedEvaluationResidual a b X z q t ω) :=
  (complexProjection q).continuous.comp (signedComplexResidual_continuous a b X z ω)

private theorem signed_timeIntegral_stronglyAdapted {Ω V : Type} [m : MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {F : Filtration Time m} {X : Ω → Path E}
    (hX : ∀ t, @Measurable Ω E (F t) (borel E) (fun ω => X ω t))
    {G : E → V} (hG : Continuous G) :
    StronglyAdapted F (fun t ω => timeIntegral (fun r => G (X ω r)) t) := by
  intro t
  have ha (s : Time) : Measurable[F s] (fun ω => X ω s) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX s
  have hp : @Measurable Ω (Path E) (F t) (pathFiltration t) X :=
    measurable_iff_comap_le.mpr (pathFiltration_comap_le F X ha t)
  exact ((pathFiltration_measurable_timeIntegral hG t).comp hp).stronglyMeasurable

theorem signedEvaluationBracket_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (z w : ℂ) (p q : Bool) : StronglyAdapted F (signedEvaluationBracket X z w p q) :=
  signed_timeIntegral_stronglyAdapted hX.2.2.1 (continuous_signedEvaluationBracketDensity z w p q)

theorem signedEvaluationBracket_continuous {Ω : Type} (X : Ω → Path E) (z w : ℂ)
    (p q : Bool) (ω : Ω) : Continuous (fun t => signedEvaluationBracket X z w p q t ω) :=
  continuous_timeIntegral_state (X ω) (continuous_signedEvaluationBracketDensity z w p q)

private theorem signedComplexCompensation_stronglyAdapted {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z w : ℂ) :
    StronglyAdapted F (signedComplexCompensation a b X z w) :=
  fun t => ((signedComplexResidual_stronglyAdapted hX z t).mul
    (signedComplexResidual_stronglyAdapted hX w t)).sub
      (signed_timeIntegral_stronglyAdapted hX.2.2.1 (continuous_signedBracket_complex z w) t)

private theorem signedComplexCompensation_continuous {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z w : ℂ) (ω : Ω) : Continuous (fun t => signedComplexCompensation a b X z w t ω) :=
  ((signedComplexResidual_continuous a b X z ω).mul
    (signedComplexResidual_continuous a b X w ω)).sub
      (continuous_timeIntegral_state (X ω) (continuous_signedBracket_complex z w))

/-- The common stopping time for every signed real evaluation characteristic. -/
noncomputable def signedEvaluationExit {Ω : Type} (X : Ω → Path E) (n : ℕ) (ω : Ω) : Time :=
  amplitudeExit (signedSizePath (X ω)) n

theorem signedEvaluationExit_exhausts {Ω : Type} (X : Ω → Path E) (ω : Ω) :
    Monotone (fun n => signedEvaluationExit X n ω) ∧
      ∀ T : Time, ∀ᶠ n in atTop, T ≤ signedEvaluationExit X n ω :=
  ⟨amplitudeExit_mono (signedSizePath (X ω)), amplitudeExit_eventually_ge (signedSizePath (X ω))⟩

theorem isStoppingTime_signedEvaluationExit {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    IsStoppingTime F (fun ω => (signedEvaluationExit X n ω : WithTop Time)) :=
  isStoppingTime_signedSizeExit X hX.2.2.1 n

/-- The state stays in its compact size sublevel up to every positive exit. -/
theorem signedEvaluation_memSublevel {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (ω : Ω) (hpos : 0 < signedEvaluationExit X n ω) {t : Time}
    (ht : t ≤ signedEvaluationExit X n ω) : X ω t ∈ {g : E | signedSize g ≤ n} :=
  (le_abs_self _).trans (amplitudeExit_through (signedSizePath (X ω)) n hpos ht)

private theorem signed_timeIntegral_bounded_beforeExit {Ω V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (X : Ω → Path E) (n : ℕ)
    {G : E → V} (hG : Continuous G) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ signedEvaluationExit X n ω → ‖timeIntegral (fun r => G (X ω r)) t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn hG.continuousOn
  have hC₀ : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨max C 0 * n, mul_nonneg hC₀ (Nat.cast_nonneg n), fun ω t ht => ?_⟩
  by_cases hpos : 0 < signedEvaluationExit X n ω
  · calc
      _ ≤ max C 0 * |(t : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro r hr
        rw [uIoc_of_le t.coe_nonneg] at hr
        have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
        exact (hC _ (signedEvaluation_memSublevel X n ω hpos (hrt.trans ht))).trans
          (le_max_left _ _)
      _ = max C 0 * (t : ℝ) := by rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      _ ≤ max C 0 * n := by
        apply mul_le_mul_of_nonneg_left ?_ hC₀
        exact_mod_cast ht.trans (amplitudeExit_le (signedSizePath (X ω)) n)
  · have hz : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simpa [hz, timeIntegral] using (mul_nonneg hC₀ (Nat.cast_nonneg n))

private theorem signedComplexResidual_bounded_beforeExit {Ω : Type} (a b : ℝ)
    (X : Ω → Path E) (z : ℂ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ signedEvaluationExit X n ω →
        ‖residual Subtype.val (signedDrift a b) X z t ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_signedSizeSublevel n).exists_bound_of_continuousOn
    (continuous_signedEvaluation_complex z).continuousOn
  obtain ⟨D, hD, hDb⟩ := signed_timeIntegral_bounded_beforeExit X n
    (continuous_signedDrift_complex a b z)
  have hB : 0 ≤ 2 * max C 0 + D := by positivity
  refine ⟨2 * max C 0 + D, hB, fun ω t ht => ?_⟩
  by_cases hpos : 0 < signedEvaluationExit X n ω
  · have hstate (s : Time) (hs : s ≤ signedEvaluationExit X n ω) : ‖(X ω s).1.1 z‖ ≤ max C 0 :=
      (hC _ (signedEvaluation_memSublevel X n ω hpos hs)).trans (le_max_left _ _)
    unfold residual
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (hDb ω t ht))
    linarith [hstate t ht, hstate 0 bot_le]
  · have hz : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simpa [hz, residual, timeIntegral] using hB

private theorem norm_complexProjection_le (q : Bool) (u : ℂ) : ‖complexProjection q u‖ ≤ ‖u‖ := by
  cases q
  · exact Complex.abs_re_le_norm u
  · exact Complex.abs_im_le_norm u

theorem signedEvaluationResidual_bounded_beforeExit {Ω : Type} (a b : ℝ)
    (X : Ω → Path E) (z : ℂ) (q : Bool) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ signedEvaluationExit X n ω → ‖signedEvaluationResidual a b X z q t ω‖ ≤ C := by
  obtain ⟨C, hC, hCb⟩ := signedComplexResidual_bounded_beforeExit a b X z n
  exact ⟨C, hC, fun ω t ht => (norm_complexProjection_le q _).trans (hCb ω t ht)⟩

theorem signedEvaluationBracket_bounded_beforeExit {Ω : Type} (X : Ω → Path E)
    (z w : ℂ) (p q : Bool) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ signedEvaluationExit X n ω → ‖signedEvaluationBracket X z w p q t ω‖ ≤ C :=
  signed_timeIntegral_bounded_beforeExit X n (continuous_signedEvaluationBracketDensity z w p q)

private theorem signedComplexCompensation_bounded_beforeExit {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (z w : ℂ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω (t : Time), t ≤ signedEvaluationExit X n ω → ‖signedComplexCompensation a b X z w t ω‖ ≤ C := by
  obtain ⟨C, hC, hCb⟩ := signedComplexResidual_bounded_beforeExit a b X z n
  obtain ⟨D, hD, hDb⟩ := signedComplexResidual_bounded_beforeExit a b X w n
  obtain ⟨B, hB, hBb⟩ := signed_timeIntegral_bounded_beforeExit X n (continuous_signedBracket_complex z w)
  refine ⟨C * D + B, by positivity, fun ω t ht => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add
    (by rw [norm_mul]; exact mul_le_mul (hCb ω t ht) (hDb ω t ht) (norm_nonneg _) hC)
    (hBb ω t ht))

private theorem martingale_stoppedComplexProjection_of_uniformBound
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {Y : Process Ω ℂ}
    (hYa : StronglyAdapted F Y) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hY : isComplexLocalMartingale P F Y) {σ : Ω → WithTop Time}
    (hσ : IsStoppingTime F σ) (C : ℝ)
    (hC : ∀ ω (t : Time), (t : WithTop Time) ≤ σ ω → ‖Y t ω‖ ≤ C) (q : Bool) :
    Martingale (stoppedProcess (fun t ω => complexProjection q (Y t ω)) σ) F P := by
  have hq : isLocalMartingale P F (fun t ω => complexProjection q (Y t ω)) := by
    cases q
    · exact hY.1
    · exact hY.2
  exact martingale_stoppedLocal_of_uniformBound
    (fun t => (complexProjection q).continuous.comp_stronglyMeasurable (hYa t))
    (fun ω => (complexProjection q).continuous.comp (hYc ω)) hq hσ C
    (fun ω t ht => (norm_complexProjection_le q _).trans (hC ω t ht))

/-- The canonical compact stop gives a true martingale for every real or
imaginary evaluation residual on the original filtration. -/
theorem signedEvaluationResidual_stoppedMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z : ℂ) (q : Bool) (n : ℕ) :
    Martingale (stoppedProcess (signedEvaluationResidual a b X z q)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time))) F (P : Measure Ω) := by
  obtain ⟨C, _, hC⟩ := signedComplexResidual_bounded_beforeExit a b X z n
  exact martingale_stoppedComplexProjection_of_uniformBound (signedComplexResidual_stronglyAdapted hX z)
    (signedComplexResidual_continuous a b X z) (hX.2.2.2.1 z).2
    (isStoppingTime_signedEvaluationExit hX n) C
    (fun ω t ht => hC ω t (WithTop.coe_le_coe.mp ht)) q

private theorem signedComplexCompensation_stoppedMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z w : ℂ) (q : Bool) (n : ℕ) :
    Martingale (stoppedProcess (fun t ω => complexProjection q (signedComplexCompensation a b X z w t ω))
      (fun ω => (signedEvaluationExit X n ω : WithTop Time))) F (P : Measure Ω) := by
  obtain ⟨C, _, hC⟩ := signedComplexCompensation_bounded_beforeExit a b X z w n
  exact martingale_stoppedComplexProjection_of_uniformBound (signedComplexCompensation_stronglyAdapted hX z w)
    (signedComplexCompensation_continuous a b X z w) (hX.2.2.2.2 z w)
    (isStoppingTime_signedEvaluationExit hX n) C
    (fun ω t ht => hC ω t (WithTop.coe_le_coe.mp ht)) q

private theorem martingale_crossProjection {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {Y Z : Process Ω ℂ}
    (hY : ∀ q, Martingale (fun t ω => complexProjection q (Y t ω)) F P)
    (hZ : ∀ q, Martingale (fun t ω => complexProjection q (Z t ω)) F P) (p q : Bool) :
    Martingale (fun t ω => crossProjection p q (Y t ω, Z t ω)) F P := by
  cases p <;> cases q
  · convert ((hY false).add (hZ false)).smul ((2 : ℝ)⁻¹) using 1
    funext t ω
    simp [crossProjection, complexProjection, Pi.add_apply, Pi.smul_apply]
    ring
  · convert ((hY true).sub (hZ true)).smul ((2 : ℝ)⁻¹) using 1
    funext t ω
    simp [crossProjection, complexProjection, Pi.sub_apply, Pi.smul_apply]
  · convert ((hY true).add (hZ true)).smul ((2 : ℝ)⁻¹) using 1
    funext t ω
    simp [crossProjection, complexProjection, Pi.add_apply, Pi.smul_apply]
    ring
  · convert ((hZ false).sub (hY false)).smul ((2 : ℝ)⁻¹) using 1
    funext t ω
    simp [crossProjection, complexProjection, Pi.sub_apply, Pi.smul_apply]

/-- The same compact stop works for every real cross or square compensator.
The bilinear and conjugate-paired complex tests are stopped on the original filtration. -/
theorem signedEvaluationBracket_stoppedCompensatedMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (z w : ℂ) (p q : Bool) (n : ℕ) :
    Martingale (stoppedProcess (fun t ω => signedEvaluationResidual a b X z p t ω *
      signedEvaluationResidual a b X w q t ω - signedEvaluationBracket X z w p q t ω)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time))) F (P : Measure Ω) := by
  let σ : Ω → WithTop Time := fun ω => (signedEvaluationExit X n ω : WithTop Time)
  have h := martingale_crossProjection
    (Y := stoppedProcess (signedComplexCompensation a b X z w) σ)
    (Z := stoppedProcess (signedComplexCompensation a b X z (conj w)) σ)
    (fun q' => signedComplexCompensation_stoppedMartingale hX z w q' n)
    (fun q' => signedComplexCompensation_stoppedMartingale hX z (conj w) q' n) p q
  convert h using 1
  funext t ω
  exact signedEvaluationCompensation_eq a b X z w p q (min (t : WithTop Time) (σ ω)).untopA ω

private theorem isLocalMartingale_of_signedEvaluationExit {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) {Y : Process Ω ℝ}
    (hY : ∀ n, Martingale (stoppedProcess Y (fun ω => (signedEvaluationExit X n ω : WithTop Time)))
      F (P : Measure Ω)) : isLocalMartingale (P : Measure Ω) F Y := by
  refine ⟨fun n ω => signedEvaluationExit X n ω, isStoppingTime_signedEvaluationExit hX,
    ae_of_all _ (fun ω => ?_), hY⟩
  obtain ⟨hmono, hEx⟩ := signedEvaluationExit_exhausts X ω
  exact ⟨fun i j hij => WithTop.coe_le_coe.mpr (hmono hij), fun k =>
    (hEx k).mono (fun _ hn => WithTop.coe_le_coe.mpr hn)⟩

theorem signedEvaluationResidual_isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z : ℂ) (q : Bool) :
    isLocalMartingale (P : Measure Ω) F (signedEvaluationResidual a b X z q) :=
  isLocalMartingale_of_signedEvaluationExit hX (signedEvaluationResidual_stoppedMartingale hX z q)

theorem signedEvaluationBracket_compensatedLocalMartingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z w : ℂ) (p q : Bool) :
    isLocalMartingale (P : Measure Ω) F (fun t ω => signedEvaluationResidual a b X z p t ω *
      signedEvaluationResidual a b X w q t ω - signedEvaluationBracket X z w p q t ω) :=
  isLocalMartingale_of_signedEvaluationExit hX (signedEvaluationBracket_stoppedCompensatedMartingale hX z w p q)

end LaguerrePolyaEvolutions
