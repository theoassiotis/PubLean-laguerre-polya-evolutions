import GLNSpde.Entire.GLLogarithmicPathResidual
import GLNSpde.Entire.GLLogarithmicCovariation
import GLNSpde.Finite.GLFiniteLogarithmicIto
import GLNSpde.Finite.ClosedGLStrictSupport
import GLNSpde.Finite.ClosedGLUniqueness
import GLNSpde.Finite.PolynomialSPDE

/-! Finite logarithmic residuals and compensated products on the exact
canonical polynomial filtration, used in Proposition 2.19. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open MatrixBougerol.ComplexItoProduct

namespace GLNSpde
open Draft

private theorem glLogProjection_norm_le (q : Bool) (v : ℂ) : ‖complexProjection q v‖ ≤ ‖v‖ := by
  cases q
  · simpa only [complexProjection, Bool.false_eq_true, ite_false, Complex.reCLM_apply, Real.norm_eq_abs]
      using Complex.abs_re_le_norm v
  · simpa only [complexProjection, ite_true, Complex.imCLM_apply, Real.norm_eq_abs]
      using Complex.abs_im_le_norm v

private theorem continuous_glLogResidual_in_time (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0) (p : Path LPPlus) :
    Continuous (fun t => glLogResidual θ z t p) := by
  have he : Continuous (fun t : Time => (p,t)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_glLogResidual_joint θ z hz).comp he

private theorem continuous_glLogCompensatedBracket_in_time (θ : ℝ) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (p : Path LPPlus) :
    Continuous (fun t => glLogCompensatedBracket θ z w t p) := by
  have he : Continuous (fun t : Time => (p,t)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_glLogCompensatedBracket_joint θ z w hz hw).comp he

private def glLogStopObservation (θ : ℝ) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (p : Path LPPlus) : Path ℝ :=
  ⟨fun t => ‖glLogResidual θ z t p‖ + ‖glLogResidual θ w t p‖,
    (continuous_glLogResidual_in_time θ z hz p).norm.add (continuous_glLogResidual_in_time θ w hw p).norm⟩

private def glLogStop (θ : ℝ) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (k : ℕ) (p : Path LPPlus) : Time := amplitudeExit (glLogStopObservation θ z w hz hw p) k

private theorem isStoppingTime_glLogStop (θ : ℝ) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (k : ℕ) :
    IsStoppingTime pathFiltration (fun p => (glLogStop θ z w hz hw k p : WithTop Time)) := by
  apply isStoppingTime_amplitudeExit (glLogStopObservation θ z w hz hw) _ k
  intro t
  change Measurable[pathFiltration t] (fun p => ‖glLogResidual θ z t p‖ + ‖glLogResidual θ w t p‖)
  letI : MeasurableSpace (Path LPPlus) := pathFiltration t
  exact (measurable_glLogResidual θ z hz t).norm.add (measurable_glLogResidual θ w hw t).norm

set_option maxHeartbeats 1300000 in
/-- The exact finite test for Proposition 2.19. Both first-order
logarithmic residuals and compensated products use the same polynomial
path law and its canonical filtration. -/
theorem glFiniteLogarithmicMartingales (θ : ℝ) (n : ℕ) (x : StrictWPlus (n+1)) :
    let μ := finiteGLPolynomialLaw (closedGLFiniteLaw θ x.val)
    (∀ z : ℂ, z.im ≠ 0 → isComplexLocalMartingale μ.toMeasure pathFiltration (glLogResidual θ z)) ∧
    ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
      isComplexLocalMartingale μ.toMeasure pathFiltration (glLogCompensatedBracket θ z w) := by
  let ν := closedGLFiniteLaw θ x.val
  have hSol : solvesSDE ν (fun v => v.val) (fun v => v.val) (fun v => glFiniteDrift θ v.val) :=
    ((closedGLFiniteFamily_specifiesFiniteLaws θ n x.val ν).mpr rfl).2
  obtain ⟨Ω, mΩ, P, F, X, B, hX, hLaw, hXa, _, hB, hInt, hEq⟩ := hSol
  have hStrict : ∀ᵐ p ∂P.toMeasure, ∀ t, StrictAnti (X p t).val := by
    apply (ae_of_ae_map hX.aemeasurable (hLaw.symm ▸ closedGLFiniteLaw_strict_positive_everywhere θ x)).mono
    exact fun _ hp t => (hp t).1
  let Y : Ω → Path LPPlus := fun w => (finiteGLPolynomial (n+1)).comp (X w)
  have hY : Measurable Y := (continuous_finiteGLPolynomial_path _).measurable.comp hX
  have hYlaw : P.toMeasure.map Y = (finiteGLPolynomialLaw ν).toMeasure := by
    change P.toMeasure.map Y = (ν.map (fun p => (finiteGLPolynomial (n+1)).comp p)).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ← hLaw, Measure.map_map
      (continuous_finiteGLPolynomial_path _).measurable hX]
    rfl
  have hYa (t : Time) : Measurable[F t] (fun w => Y w t) := by
    have h := hXa t
    rw [← BorelSpace.measurable_eq (α := WPlus (n+1))] at h
    exact (finiteGLPolynomial (n+1)).continuous.measurable.comp h
  have hFil := pathFiltration_comap_le F Y hYa
  let U : Process Ω (Fin (n+1) → ℝ) := fun t w => scaledRow (X w t).val
  have hUa : StronglyAdapted F U := stronglyAdapted_scaledRow X hXa
  have hUc : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => U t w) := ae_of_all _ (continuous_scaledRow_path X)
  let K (z : ℂ) (j : Fin (n+1)) := glLogNoise U z j
  let hKa z hz j := glLogNoise_adapted hUa z hz j
  let hKc z hz j := glLogNoise_continuous hUc z hz j
  let M (z : ℂ) : Process Ω ℂ := fun t w => glLogResidual θ z t (Y w)
  have hMa (z : ℂ) (hz : z.im ≠ 0) : StronglyAdapted F (M z) :=
    fun t => (measurable_glLogResidual θ z hz t).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr (hFil t))
  have hMc (z : ℂ) (hz : z.im ≠ 0) : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => M z t w) :=
    ae_of_all _ fun w => continuous_glLogResidual_in_time θ z hz (Y w)
  have hM0 (z : ℂ) (w : Ω) : M z 0 w = 0 := glLogResidual_zero θ z (Y w)
  have hRep (z : ℂ) (hz : z.im ≠ 0) (q : Bool) (T : Time) :
      complexCoordinate (M z) q T =ᵐ[P.toMeasure] fun w => ∑ j,
        driverIto hB j (complexCoordinate (K z j) q) (complexCoordinate_adapted (hKa z hz j) q)
          (complexCoordinate_continuous (hKc z hz j) q) T w := by
    have h := finiteGLLog_ito_fixedTime θ (Nat.succ_pos _) X hB hXa
      (hInt.mono fun _ hi i t => hi i t) hEq hStrict (complexProjection q) z hz T
    filter_upwards [h] with w hw
    rw [complexCoordinate_eq_projection]
    change complexProjection q (glLogResidual θ z T (Y w)) = _
    unfold glLogResidual timeIntegral
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    have hVal (s : Time) : (Y w s).val = reversePolynomialEntire (U s w) := rfl
    simp_rw [hVal]
    cases q <;> exact hw
  have hL (z : ℂ) (hz : z.im ≠ 0) (q : Bool) :
      isLocalMartingale (P.toMeasure.map Y) pathFiltration (fun t p => complexProjection q (glLogResidual θ z t p)) := by
    refine isLocalMartingale_map_of_finite_ito hY hFil hB id
      (fun j => complexCoordinate (K z j) q)
      (fun j => complexCoordinate_adapted (hKa z hz j) q)
      (fun j => complexCoordinate_continuous (hKc z hz j) q) _
      (fun t => (complexProjection q).continuous.comp_stronglyMeasurable
        (measurable_glLogResidual θ z hz t).stronglyMeasurable)
      (fun p => (complexProjection q).continuous.comp (continuous_glLogResidual_in_time θ z hz p))
      (fun p => by simp [glLogResidual_zero])
      (fun t => (hRep z hz q t).mono fun _ ht => by simpa only [complexCoordinate_eq_projection, M, id_eq] using ht)
      (glLogStop θ z z hz hz) (isStoppingTime_glLogStop θ z z hz hz)
      (fun p => amplitudeExit_mono (glLogStopObservation θ z z hz hz p))
      (fun p k => amplitudeExit_eventually_ge (glLogStopObservation θ z z hz hz p) k) ?_
    intro k
    obtain ⟨C, hC⟩ := exists_glLogParticleNoise_bound z hz
    refine ⟨⌈(C : ℝ)⌉₊, ae_of_all _ fun w _ j t _ => ?_⟩
    rw [complexCoordinate_eq_projection]
    exact (glLogProjection_norm_le q _).trans ((hC (U t w j)).trans (Nat.le_ceil _))
  have hLB (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (q : Bool) :
      isLocalMartingale (P.toMeasure.map Y) pathFiltration (fun t p => complexProjection q (glLogCompensatedBracket θ z w t p)) := by
    let A (j : Fin (n+1) ⊕ Fin (n+1)) : Process Ω ℂ :=
      j.elim (fun i t p => M z t p * K w i t p) (fun i t p => K z i t p * M w t p)
    have hAa (j : Fin (n+1) ⊕ Fin (n+1)) : StronglyAdapted F (A j) := by
      cases j with
      | inl i => exact fun t => (hMa z hz t).mul (hKa w hw i t)
      | inr i => exact fun t => (hKa z hz i t).mul (hMa w hw t)
    have hAc (j : Fin (n+1) ⊕ Fin (n+1)) : ∀ᵐ p ∂P.toMeasure, Continuous (fun t => A j t p) := by
      cases j with
      | inl i => exact ((hMc z hz).and (hKc w hw i)).mono fun _ h => h.1.mul h.2
      | inr i => exact ((hKc z hz i).and (hMc w hw)).mono fun _ h => h.1.mul h.2
    have h := complex_compensatedProduct_ito hB (M z) (M w) (hMa z hz) (hMa w hw) (hMc z hz) (hMc w hw)
      (hM0 z) (hM0 w) (K z) (K w) (hKa z hz) (hKa w hw) (hKc z hz) (hKc w hw) (hRep z hz) (hRep w hw) q
    refine isLocalMartingale_map_of_finite_ito hY hFil hB (Sum.elim id id)
      (fun j => complexCoordinate (A j) q)
      (fun j => complexCoordinate_adapted (hAa j) q)
      (fun j => complexCoordinate_continuous (hAc j) q) _
      (fun t => (complexProjection q).continuous.comp_stronglyMeasurable
        (measurable_glLogCompensatedBracket θ z w hz hw t).stronglyMeasurable)
      (fun p => (complexProjection q).continuous.comp (continuous_glLogCompensatedBracket_in_time θ z w hz hw p))
      (fun p => by simp [glLogCompensatedBracket_zero])
      ?_ (glLogStop θ z w hz hw) (isStoppingTime_glLogStop θ z w hz hw)
      (fun p => amplitudeExit_mono (glLogStopObservation θ z w hz hw p))
      (fun p k => amplitudeExit_eventually_ge (glLogStopObservation θ z w hz hw p) k) ?_
    · intro T
      filter_upwards [h] with p hp
      have he (t : Time) : glLogCovariationDensity (Y p t).val z w = ∑ i, K z i t p * K w i t p :=
        mixed_deriv_logarithmicCovariationKernel_reversePolynomial (U t p) hz hw
      simpa only [glLogCompensatedBracket, he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        A, M, id_eq] using hp T
    · intro k
      obtain ⟨C, hC⟩ := exists_glLogParticleNoise_bound z hz
      obtain ⟨D, hD⟩ := exists_glLogParticleNoise_bound w hw
      refine ⟨⌈(k : ℝ) * ((C : ℝ) + D)⌉₊, ae_of_all _ fun p hp j t ht => ?_⟩
      have hb := amplitudeExit_through (glLogStopObservation θ z w hz hw (Y p)) k hp ht
      have hb' : ‖M z t p‖ + ‖M w t p‖ ≤ (k : ℝ) := by
        change ‖‖M z t p‖ + ‖M w t p‖‖ ≤ (k : ℝ) at hb
        rwa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hb
      rw [complexCoordinate_eq_projection]
      apply (glLogProjection_norm_le q _).trans
      refine le_trans ?_ (Nat.le_ceil ((k : ℝ) * ((C : ℝ) + D)))
      cases j with
      | inl i =>
        change ‖M z t p * K w i t p‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (by linarith [norm_nonneg (M w t p)])
          ((hD (U t p i)).trans (le_add_of_nonneg_left C.coe_nonneg)) (norm_nonneg _) (Nat.cast_nonneg _)
      | inr i =>
        change ‖K z i t p * M w t p‖ ≤ _
        rw [norm_mul, mul_comm]
        exact mul_le_mul (by linarith [norm_nonneg (M z t p)])
          ((hC (U t p i)).trans (le_add_of_nonneg_right D.coe_nonneg)) (norm_nonneg _) (Nat.cast_nonneg _)
  change (∀ z : ℂ, z.im ≠ 0 → isComplexLocalMartingale (finiteGLPolynomialLaw ν).toMeasure
    pathFiltration (glLogResidual θ z)) ∧ _
  rw [← hYlaw]
  constructor
  · intro z hz
    exact ⟨hL z hz false, hL z hz true⟩
  · intro z w hz hw
    exact ⟨hLB z w hz hw false, hLB z w hz hw true⟩

/-- Proposition 2.19 on the actual GL entire path law, for every enhanced
initial state and all pairs of nonreal spectral points. -/
theorem proposition219_proved (θ : ℝ) (v : UpsilonPlus) :
    let μ := (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))
    (∀ z : ℂ, z.im ≠ 0 → isComplexLocalMartingale μ pathFiltration (glLogResidual θ z)) ∧
    ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
      isComplexLocalMartingale μ pathFiltration (glLogCompensatedBracket θ z w) :=
  glLogarithmicSPDE_of_finiteTests θ (glFiniteLogarithmicMartingales θ) v

end GLNSpde
