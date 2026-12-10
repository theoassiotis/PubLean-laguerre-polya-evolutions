module

public import GLNSpde.Finite.PolynomialIto
public import GLNSpde.Finite.PolynomialLocalization
public import GLNSpde.Entire.Covariation
public import GLNSpde.Stochastic.ComplexCompensator
public import GLNSpde.Stochastic.LocalItoMartingale

/-! The canonical polynomial SPDE of Proposition 2.17 on the law of a
finite weak solution, with the time-null collision condition explicit. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open MatrixBougerol.ComplexItoProduct

namespace GLNSpde

open Draft

/-- Complex bilinear product minus the integral of the bracket density. -/
noncomputable def glCompensatedBracket (θ : ℝ) (z w : ℂ) (t : Time) (p : Path LPPlus) : ℂ :=
  (glResidualPath θ p t).1 z * (glResidualPath θ p t).1 w -
    timeIntegral (fun r => covariationDensity (p r).1.1 z w) t

theorem continuous_glResidual_eval (θ : ℝ) (p : Path LPPlus) (z : ℂ) :
    Continuous (fun t => (glResidualPath θ p t).1 z) :=
  ((continuous_eval_const z).comp continuous_subtype_val).comp (glResidualPath θ p).continuous

private theorem continuous_glBracketDensity (z w : ℂ) :
    Continuous (fun f : LPPlus => covariationDensity f.1.1 z w) :=
  continuous_covariationDensity_entire.comp
    (continuous_subtype_val.prodMk (show Continuous (fun _ : LPPlus => (z, w)) from continuous_const))

theorem continuous_glCompensatedBracket (θ : ℝ) (p : Path LPPlus) (z w : ℂ) :
    Continuous (fun t => glCompensatedBracket θ z w t p) := by
  have h : Continuous (fun t : Time =>
      timeIntegral (fun r => covariationDensity (p r).1.1 z w) t) := by
    unfold timeIntegral
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : Time) r => covariationDensity (p r.toNNReal).1.1 z w)
    · exact (continuous_glBracketDensity z w).comp
        (p.continuous.comp (continuous_real_toNNReal.comp continuous_snd))
    · exact NNReal.continuous_coe
  exact ((continuous_glResidual_eval θ p z).mul (continuous_glResidual_eval θ p w)).sub h

theorem measurable_glCompensatedBracket (θ : ℝ) (z w : ℂ) (t : Time) :
    Measurable[pathFiltration t] (glCompensatedBracket θ z w t) :=
  ((measurable_glResidual_eval θ t z).mul (measurable_glResidual_eval θ t w)).sub
    (pathFiltration_measurable_timeIntegral (continuous_glBracketDensity z w) t)

theorem glCompensatedBracket_zero (θ : ℝ) (p : Path LPPlus) (z w : ℂ) :
    glCompensatedBracket θ z w 0 p = 0 := by
  simp [glCompensatedBracket, glResidualPath_eval_zero, timeIntegral]

private theorem norm_complexProjection_le (q : Bool) (u : ℂ) : ‖complexProjection q u‖ ≤ ‖u‖ := by
  cases q
  · exact Complex.abs_re_le_norm u
  · exact Complex.abs_im_le_norm u

/-- The finite pushforward law solves (46)–(47) given a Brownian realization of
(7) with time-null nonzero ties. The zeros may have arbitrary multiplicity.
The martingale and its bracket are taken in the canonical polynomial filtration. -/
theorem finiteGLPolynomial_isSPDEMartingale_of_realization {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (θ : ℝ) (P : ProbabilityMeasure Ω) (F : Filtration Time mΩ)
    (Y : Ω → Path (WPlus n)) (B : Fin n → Ω → Path ℝ) (hY : Measurable Y)
    (hYa : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun ω => Y ω t))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ i t,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).1 i) volume 0 (t : ℝ))
    (hSDE : ∀ i t, TendstoInMeasure (P : Measure Ω)
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (hs : ∀ T : Time, ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → scaledRow (Y ω r.toNNReal).1 i = scaledRow (Y ω r.toNNReal).1 j →
        scaledRow (Y ω r.toNNReal).1 i = 0) :
    isSPDEMartingale Subtype.val (P.map (fun ω => (finiteGLPolynomial n).comp (Y ω)))
      (glDrift θ) 1 (glResidualPath θ) := by
  let Z : Ω → Path LPPlus := fun ω => (finiteGLPolynomial n).comp (Y ω)
  have hZ : Measurable Z := (continuous_finiteGLPolynomial_path n).measurable.comp hY
  have hZa (t : Time) : Measurable[F t] (fun ω => Z ω t) := by
    have hYt : Measurable[F t] (fun ω => Y ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hYa t
    exact (finiteGLPolynomial n).continuous.measurable.comp hYt
  have hFil : ∀ t, (@pathFiltration LPPlus _ _ _ t).comap Z ≤ F t :=
    pathFiltration_comap_le F Z hZa
  let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
  have hXa : StronglyAdapted F X := stronglyAdapted_scaledRow Y hYa
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) :=
    Eventually.of_forall (continuous_scaledRow_path Y)
  have ha (i : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hint] with ω hω
    intro s t
    simpa only [X, glFiniteDrift_scaledRow] using
      ((hω i s).symm.trans (hω i t)).const_mul ((n : ℝ)⁻¹)
  let K (z : ℂ) (j : Fin n) : Process Ω ℂ := fun t ω => glMartingaleCoefficient (X t ω) j z
  have hKa (z : ℂ) (j : Fin n) : StronglyAdapted F (K z j) := fun t =>
    ((continuous_glMartingaleCoefficient j).comp (continuous_id.prodMk continuous_const))
      |>.comp_stronglyMeasurable (hXa t)
  have hKc (z : ℂ) (j : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => K z j t ω) :=
    hXc.mono fun _ hc => (continuous_glMartingaleCoefficient j).comp (hc.prodMk continuous_const)
  let R (z : ℂ) : Process (Path LPPlus) ℂ := fun t p => (glResidualPath θ p t).1 z
  let M (z : ℂ) : Process Ω ℂ := fun t ω => R z t (Z ω)
  have hRa (z : ℂ) : StronglyAdapted pathFiltration (R z) :=
    fun t => (measurable_glResidual_eval θ t z).stronglyMeasurable
  have hMa (z : ℂ) : StronglyAdapted F (M z) := fun t =>
    (hRa z t).comp_measurable (measurable_iff_comap_le.mpr (hFil t))
  have hMc (z : ℂ) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => M z t ω) :=
    Eventually.of_forall fun ω => continuous_glResidual_eval θ (Z ω) z
  have hM0 (z : ℂ) (ω : Ω) : M z 0 ω = 0 := glResidualPath_eval_zero θ (Z ω) z
  have hRep (z : ℂ) (q : Bool) (T : Time) : complexCoordinate (M z) q T =ᵐ[(P : Measure Ω)]
      fun ω => ∑ j, driverIto hB j (complexCoordinate (K z j) q) (complexCoordinate_adapted (hKa z j) q)
        (complexCoordinate_continuous (hKc z j) q) T ω := by
    have h := finiteGLPolynomial_ito_fixedTime θ X hB hXa hXc ha
      (scaledGLSDE_residual θ Y hB hYa hSDE) (complexProjection q) z T (hs T)
    have he (t : Time) (ω : Ω) : (((Z ω t).1.1 : ℂ → ℂ)) = reversePolynomial (X t ω) := rfl
    have hnoise (j : Fin n) : complexCoordinate (K z j) q =
        polynomialNoise X (complexProjection q) z j := by
      funext t ω
      rw [complexCoordinate_eq_projection]
      rfl
    filter_upwards [h] with ω hω
    rw [complexCoordinate_eq_projection]
    change complexProjection q ((glResidualPath θ (Z ω) T).1 z) = _
    rw [glResidualPath_eval, he, he]
    simp_rw [he, timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
    simpa only [hnoise] using hω
  have hLocal (z : ℂ) (q : Bool) : isLocalMartingale ((P : Measure Ω).map Z) pathFiltration
      (fun t p => complexProjection q (R z t p)) := by
    refine isLocalMartingale_map_of_finite_ito hZ hFil hB id
      (fun j => complexCoordinate (K z j) q)
      (fun j => complexCoordinate_adapted (hKa z j) q)
      (fun j => complexCoordinate_continuous (hKc z j) q)
      _ (fun t => (complexProjection q).continuous.comp_stronglyMeasurable (hRa z t))
      (fun p => (complexProjection q).continuous.comp (continuous_glResidual_eval θ p z))
      (fun p => by simp [R, glResidualPath_eval_zero])
      (fun t => (hRep z q t).mono fun ω h => by
        simpa only [complexCoordinate_eq_projection, M, id_eq] using h)
      glPolynomialStop isStoppingTime_glPolynomialStop monotone_glPolynomialStop
      (fun p k => eventually_le_glPolynomialStop p k) ?_
    intro k
    obtain ⟨C, hC⟩ := finiteGLPolynomial_prefix_bound n k θ z
    refine ⟨⌈(C : ℝ)⌉₊, Eventually.of_forall fun ω hp j t ht => ?_⟩
    rw [complexCoordinate_eq_projection]
    exact (norm_complexProjection_le q _).trans (((hC (Y ω) hp t ht).2 j).trans (Nat.le_ceil _))
  have hLocalBracket (z w : ℂ) (q : Bool) : isLocalMartingale ((P : Measure Ω).map Z) pathFiltration
      (fun t p => complexProjection q (glCompensatedBracket θ z w t p)) := by
    let L (j : Fin n ⊕ Fin n) : Process Ω ℂ :=
      j.elim (fun a t ω => M z t ω * K w a t ω) (fun a t ω => K z a t ω * M w t ω)
    have hLa (j : Fin n ⊕ Fin n) : StronglyAdapted F (L j) := by
      cases j with
      | inl a => exact fun t => (hMa z t).mul (hKa w a t)
      | inr a => exact fun t => (hKa z a t).mul (hMa w t)
    have hLc (j : Fin n ⊕ Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => L j t ω) := by
      cases j with
      | inl a => exact ((hMc z).and (hKc w a)).mono (fun _ h => h.1.mul h.2)
      | inr a => exact ((hKc z a).and (hMc w)).mono (fun _ h => h.1.mul h.2)
    have h := complex_compensatedProduct_ito hB (M z) (M w) (hMa z) (hMa w) (hMc z) (hMc w)
      (hM0 z) (hM0 w) (K z) (K w) (hKa z) (hKa w) (hKc z) (hKc w) (hRep z) (hRep w) q
    refine isLocalMartingale_map_of_finite_ito hZ hFil hB (Sum.elim id id)
      (fun j => complexCoordinate (L j) q)
      (fun j => complexCoordinate_adapted (hLa j) q)
      (fun j => complexCoordinate_continuous (hLc j) q)
      _ (fun t => ((complexProjection q).continuous.measurable.comp
        (measurable_glCompensatedBracket θ z w t)).stronglyMeasurable)
      (fun p => (complexProjection q).continuous.comp (continuous_glCompensatedBracket θ p z w))
      (fun p => by simp [glCompensatedBracket_zero])
      ?_ glPolynomialStop isStoppingTime_glPolynomialStop monotone_glPolynomialStop
      (fun p k => eventually_le_glPolynomialStop p k) ?_
    · intro T
      filter_upwards [h] with ω hω
      have he (t : Time) :
          covariationDensity ((Z ω t).1.1 : ℂ → ℂ) z w =
            ∑ j, K z j t ω * K w j t ω :=
        (finiteGLCovariationIdentity_proved n (X t ω) z w).symm
      simpa only [glCompensatedBracket, he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        L, id_eq] using hω T
    · intro k
      obtain ⟨C, hC⟩ := finiteGLPolynomial_prefix_bound n k θ z
      obtain ⟨D, hD⟩ := finiteGLPolynomial_prefix_bound n k θ w
      refine ⟨⌈(C : ℝ) * (D : ℝ)⌉₊, Eventually.of_forall fun ω hp j t ht => ?_⟩
      rw [complexCoordinate_eq_projection]
      apply (norm_complexProjection_le q _).trans
      refine le_trans ?_ (Nat.le_ceil ((C : ℝ) * (D : ℝ)))
      cases j with
      | inl a =>
        change ‖M z t ω * K w a t ω‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul ((hC (Y ω) hp t ht).1) ((hD (Y ω) hp t ht).2 a)
          (norm_nonneg _) C.coe_nonneg
      | inr a =>
        change ‖K z a t ω * M w t ω‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul ((hC (Y ω) hp t ht).2 a) ((hD (Y ω) hp t ht).1)
          (norm_nonneg _) C.coe_nonneg
  refine ⟨(continuous_glResidualPath θ).measurable, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun p t z => ?_
    rw [glResidualPath_eval]
    ring
  · intro z
    exact ⟨hLocal z false, hLocal z true⟩
  · intro z w
    simpa only [isComplexLocalMartingale, glCompensatedBracket, Complex.ofReal_one, one_mul,
      complexProjection, Bool.false_eq_true, ite_false, ite_true, Complex.reCLM_apply,
      Complex.imCLM_apply, ProbabilityMeasure.toMeasure_map] using
      And.intro (hLocalBracket z w false) (hLocalBracket z w true)

theorem finiteGLPolynomial_solvesSPDE_of_realization {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (θ : ℝ) (P : ProbabilityMeasure Ω) (F : Filtration Time mΩ)
    (Y : Ω → Path (WPlus n)) (B : Fin n → Ω → Path ℝ) (hY : Measurable Y)
    (hYa : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun ω => Y ω t))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ i t,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).1 i) volume 0 (t : ℝ))
    (hSDE : ∀ i t, TendstoInMeasure (P : Measure Ω)
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (hs : ∀ T : Time, ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → scaledRow (Y ω r.toNNReal).1 i = scaledRow (Y ω r.toNNReal).1 j →
        scaledRow (Y ω r.toNNReal).1 i = 0) :
    solvesSPDE Subtype.val (P.map (fun ω => (finiteGLPolynomial n).comp (Y ω))) (glDrift θ) 1 :=
  ⟨glResidualPath θ, finiteGLPolynomial_isSPDEMartingale_of_realization θ P F Y B hY hYa hB hint hSDE hs⟩

end GLNSpde
