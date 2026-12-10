module

public import GLNSpde.Finite.MatrixGLSpectral
public import MatrixBougerol.GeneralContinuousVectorIto

/-! Actual C² Itô bridge for the left Gram process. Global C² test functions
are used here; the local eigenvalue extensions and stopping required to use
ordered spectral maps remain explicit external obligations. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.GeneralContinuousVectorIto

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Actual real coordinates of the left Gram process. -/
noncomputable def glGramCoordinates {n : ℕ} {Ω : Type} (M : Process Ω (ComplexMatrix n)) :
    Process Ω (MatrixDriver n → ℝ) := fun t ω => coordinatesOfMatrix (glLeftGram (M t ω))

/-- Exact unscaled Gram drift in the real coordinate representation. -/
noncomputable def glGramCoordinateDrift {n : ℕ} {Ω : Type} (θ : ℝ)
    (M : Process Ω (ComplexMatrix n)) : Process Ω (MatrixDriver n → ℝ) :=
  fun t ω => coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram (M t ω))

/-- The real matrix coefficients driven by the original independent real drivers. -/
noncomputable def glGramCoordinateDiffusion {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (c q : MatrixDriver n) : Process Ω ℝ :=
  fun t ω => coordinatesOfMatrix (glLeftGramDiffusion q (M t ω)) c

private theorem continuous_gramCoordinates {n : ℕ} :
    Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix (glLeftGram M)) := by
  apply continuous_pi
  intro c
  have hc : Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix M c) :=
    MatrixBougerol.JointSourceMatrices.continuous_entry c.2.2 c.1 c.2.1
  exact hc.comp (by unfold glLeftGram; fun_prop)

/-- Adaptedness of the actual coordinate Gram process. -/
theorem glGramCoordinates_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M) :
    StronglyAdapted F (glGramCoordinates M) := fun t =>
  continuous_gramCoordinates.comp_stronglyMeasurable (hMa t)

/-- Continuity of the actual coordinate Gram process. -/
theorem glGramCoordinates_continuous {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (M : Process Ω (ComplexMatrix n))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => glGramCoordinates M t ω) :=
  hMc.mono fun _ hc => continuous_gramCoordinates.comp hc

/-- Actual coordinate Gram noise is adapted. -/
theorem glGramCoordinateDiffusion_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (c q : MatrixDriver n) : StronglyAdapted F (glGramCoordinateDiffusion M c q) :=
  matrixEntryCoordinate_adapted F _ (glLeftGramDiffusion_adapted F M hMa q) c.2.2 c.1 c.2.1

/-- Actual coordinate Gram noise is continuous. -/
theorem glGramCoordinateDiffusion_continuous {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (M : Process Ω (ComplexMatrix n))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (c q : MatrixDriver n) :
    ∀ᵐ ω ∂P, Continuous (fun t => glGramCoordinateDiffusion M c q t ω) :=
  matrixEntryCoordinate_continuous _ (glLeftGramDiffusion_continuous M hMc q) c.2.2 c.1 c.2.1

/-- The exact canonical first derivative stochastic integral in the Gram
Itô formula. This is a constructed integral, not a martingale premise. -/
noncomputable def glGramPartialIto {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (E : (MatrixDriver n → ℝ) → ℝ) (hE : ContDiff ℝ 2 E) (c q : MatrixDriver n) : Process Ω ℝ :=
  partialIto (hB q) F (hBa q) (hind q) (glGramCoordinates M)
    (glGramCoordinates_adapted F M hMa) (glGramCoordinates_continuous M hMc)
    (glGramCoordinateDiffusion M c q) (glGramCoordinateDiffusion_adapted F M hMa c q)
    (glGramCoordinateDiffusion_continuous M hMc c q) E hE c

/-- Actual smooth-test Itô formula for the Gram process, with the complete
shared-driver Hessian contraction and no coefficient or moment bounds. -/
theorem glMatrix_leftGram_smoothIto {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (E : (MatrixDriver n → ℝ) → ℝ) (hE : ContDiff ℝ 2 E) (T : Time) :
    (fun ω => E (glGramCoordinates M T ω) - E (glGramCoordinates M 0 ω)) =ᵐ[P]
      fun ω => (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc E hE c q T ω) +
        (∑ c, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorPartial E c (glGramCoordinates M r.toNNReal ω) * glGramCoordinateDrift θ M r.toNNReal ω c) +
        (1/2 : ℝ) * ∑ c, ∑ d, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial E c d (glGramCoordinates M r.toNNReal ω) * ∑ q,
            glGramCoordinateDiffusion M c q r.toNNReal ω * glGramCoordinateDiffusion M d q r.toNNReal ω := by
  have hRI := glMatrix_leftGram_ito B hB F hBa hind hcross hjoint M hMa hMc θ hMI
  have hAc : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t => glGramCoordinateDrift θ M t ω c) := by
    intro c
    have hc : Continuous (fun M : ComplexMatrix n =>
        coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M) c) := by
      have hp : Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix M c) :=
        MatrixBougerol.JointSourceMatrices.continuous_entry c.2.2 c.1 c.2.1
      exact hp.comp ((by unfold glLeftGram; fun_prop : Continuous (glLeftGram (n := n))).const_smul (2*(θ : ℂ) + 2*(n : ℂ)))
    exact hMc.mono fun _ hh => hc.comp hh
  have ha (c) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => glGramCoordinateDrift θ M r.toNNReal ω c) volume s t :=
    (hAc c).mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have hXI (c : MatrixDriver n) (S : Time) :
      (fun ω => glGramCoordinates M S ω c - glGramCoordinates M 0 ω c -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), glGramCoordinateDrift θ M r.toNNReal ω c) =ᵐ[P]
      fun ω => ∑ q, continuousLocalIto (hB q) F (hBa q) (hind q)
        (glGramCoordinateDiffusion M c q) (glGramCoordinateDiffusion_adapted F M hMa c q)
        (glGramCoordinateDiffusion_continuous M hMc c q) S ω := by
    filter_upwards [hRI] with ω hω
    have hh := hω S c.2.2 c.1 c.2.1
    unfold MatrixBougerol.VariationIto.coordinateItoSum at hh
    have hcoeff (q : MatrixDriver n) :
        matrixEntryCoordinate (fun t ω => glLeftGramDiffusion q (M t ω)) c.2.2 c.1 c.2.1 =
          glGramCoordinateDiffusion M c q := rfl
    simp_rw [hcoeff] at hh
    apply (sub_eq_iff_eq_add).mpr
    simpa only [glGramCoordinates, glGramCoordinateDrift, matrixEntryCoordinate,
      MatrixBougerol.ComplexItoProduct.complexCoordinate, coordinatesOfMatrix, add_comm] using hh
  exact continuous_vector_ito_C2_fixedTime B hB F hBa hind hcross hjoint
    (glGramCoordinates M) (glGramCoordinateDrift θ M) (glGramCoordinateDiffusion M)
    (glGramCoordinates_adapted F M hMa) (glGramCoordinates_continuous M hMc) ha
    (glGramCoordinateDiffusion_adapted F M hMa) (glGramCoordinateDiffusion_continuous M hMc)
    hXI E hE T

/-- The literal drift expression supplied by the checked finite-vector Itô
formula when applied to a smooth test of the Gram coordinates. -/
noncomputable def glGramGenerator {n : ℕ} (θ : ℝ) (E : (MatrixDriver n → ℝ) → ℝ)
    (M : ComplexMatrix n) : ℝ :=
  (∑ c, vectorPartial E c (coordinatesOfMatrix (glLeftGram M)) *
    coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M) c) +
  (1/2 : ℝ) * ∑ c, ∑ d, vectorSecondPartial E c d (coordinatesOfMatrix (glLeftGram M)) *
    ∑ q : MatrixDriver n, coordinatesOfMatrix (glLeftGramDiffusion q M) c *
      coordinatesOfMatrix (glLeftGramDiffusion q M) d

/-- Exact bridge from the actual Gram smooth-test generator to the
simple-spectrum generator in any specified unitary eigenframe. -/
theorem glGramGenerator_eq_spectral {n : ℕ} (M U : ComplexMatrix n) (x : Fin n → ℝ)
    (i : Fin n) (θ : ℝ) (E : (MatrixDriver n → ℝ) → ℝ)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (h : GLSpectralDerivativesInFrameAt E M U x i D H) :
    glGramGenerator θ E M = (2*θ + 2*(n : ℝ))*x i + 4*finiteInteraction 0 x i :=
  glSpectral_frame_vector_generator M U x i θ E D H h

/-- Finite coordinate time-integral assembly for a continuous matrix path.
This is the deterministic adapter joining the vector Itô formula to the
single generator integral used by the spectral argument. -/
theorem glGramGenerator_timeIntegral {n : ℕ} (θ : ℝ) (E : (MatrixDriver n → ℝ) → ℝ)
    (hE : ContDiff ℝ 2 E) (M : Time → ComplexMatrix n) (hM : Continuous M) (T : Time) :
    timeIntegral (fun t => glGramGenerator θ E (M t)) T =
      (∑ c, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorPartial E c (coordinatesOfMatrix (glLeftGram (M r.toNNReal))) *
          coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram (M r.toNNReal)) c) +
      (1/2 : ℝ) * ∑ c, ∑ d, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial E c d (coordinatesOfMatrix (glLeftGram (M r.toNNReal))) *
          ∑ q : MatrixDriver n, coordinatesOfMatrix (glLeftGramDiffusion q (M r.toNNReal)) c *
            coordinatesOfMatrix (glLeftGramDiffusion q (M r.toNNReal)) d := by
  let L := fun c (r : ℝ) => vectorPartial E c (coordinatesOfMatrix (glLeftGram (M r.toNNReal))) *
    coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram (M r.toNNReal)) c
  let Q := fun c d (r : ℝ) => vectorSecondPartial E c d (coordinatesOfMatrix (glLeftGram (M r.toNNReal))) *
    ∑ q : MatrixDriver n, coordinatesOfMatrix (glLeftGramDiffusion q (M r.toNNReal)) c *
      coordinatesOfMatrix (glLeftGramDiffusion q (M r.toNNReal)) d
  have hX : Continuous (fun r : ℝ => coordinatesOfMatrix (glLeftGram (M r.toNNReal))) :=
    continuous_gramCoordinates.comp (hM.comp continuous_real_toNNReal)
  have hC (c : MatrixDriver n) : Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix M c) :=
    MatrixBougerol.JointSourceMatrices.continuous_entry c.2.2 c.1 c.2.1
  have hR : Continuous (fun r : ℝ => glLeftGram (M r.toNNReal)) :=
    (by unfold glLeftGram; fun_prop : Continuous (glLeftGram (n := n))).comp (hM.comp continuous_real_toNNReal)
  have hL (c) : IntegrableOn (L c) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((vectorPartial_continuous E hE c).comp hX).mul
        ((hC c).comp (hR.const_smul (2*(θ : ℂ) + 2*(n : ℂ))))).intervalIntegrable _ _)
  have hQ (c d) : IntegrableOn (Q c d) (Ioc 0 (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    apply Continuous.intervalIntegrable
    apply ((vectorSecondPartial_continuous E hE c d).comp hX).mul
    apply continuous_finsetSum
    intro q _
    exact (((hC c).comp (continuous_glLeftGramDiffusion q)).comp (hM.comp continuous_real_toNNReal)).mul
      (((hC d).comp (continuous_glLeftGramDiffusion q)).comp (hM.comp continuous_real_toNNReal))
  have hLs : IntegrableOn (fun r => ∑ c, L c r) (Ioc 0 (T : ℝ)) :=
    integrable_finsetSum _ (fun c _ => hL c)
  have hQs (c) : IntegrableOn (fun r => ∑ d, Q c d r) (Ioc 0 (T : ℝ)) :=
    integrable_finsetSum _ (fun d _ => hQ c d)
  have hQss : IntegrableOn (fun r => ∑ c, ∑ d, Q c d r) (Ioc 0 (T : ℝ)) :=
    integrable_finsetSum _ (fun c _ => hQs c)
  change (∫ r in (0 : ℝ)..(T : ℝ), (∑ c, L c r) + (1/2 : ℝ)*(∑ c, ∑ d, Q c d r)) = _
  rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_add hLs (hQss.const_mul _),
    integral_finsetSum _ (fun c _ => hL c), integral_const_mul,
    integral_finsetSum _ (fun c _ => hQs c)]
  simp_rw [integral_finsetSum _ (fun d _ => hQ _ d)]
  rfl

/-- The actual smooth Gram Itô formula with its single exact generator
integral, ready for local spectral test-function extensions. -/
theorem glMatrix_leftGram_generatorIto {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (E : (MatrixDriver n → ℝ) → ℝ) (hE : ContDiff ℝ 2 E) (T : Time) :
    (fun ω => E (glGramCoordinates M T ω) - E (glGramCoordinates M 0 ω)) =ᵐ[P]
      fun ω => (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc E hE c q T ω) +
        timeIntegral (fun t => glGramGenerator θ E (M t ω)) T := by
  have h := glMatrix_leftGram_smoothIto B hB F hBa hind hcross hjoint M hMa hMc θ hMI E hE T
  filter_upwards [h, hMc] with ω hω hc
  rw [glGramGenerator_timeIntegral θ E hE (fun t => M t ω) hc T]
  simpa only [glGramCoordinates, glGramCoordinateDrift, glGramCoordinateDiffusion, add_assoc] using hω

/-- Conditional actual spectral Itô bridge on each path that stays in a
region where a specified global smooth extension has the exact simple-
spectrum derivatives. The conditional event is not assumed to have full
measure. This supports the subsequent local stopping/patching argument. -/
theorem glMatrix_leftGram_spectralIto_onPath {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (E : (MatrixDriver n → ℝ) → ℝ) (hE : ContDiff ℝ 2 E) (T : Time)
    (x : Process Ω (Fin n → ℝ)) (i : Fin n) :
    ∀ᵐ ω ∂P,
      (∀ t : Time, t ≤ T → ∃ (U : ComplexMatrix n)
        (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
        (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ)),
        GLSpectralDerivativesInFrameAt E (M t ω) U (x t ω) i D H) →
      x T ω i - x 0 ω i =
        (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc E hE c q T ω) +
          timeIntegral (fun t => (2*θ + 2*(n : ℝ))*x t ω i + 4*finiteInteraction 0 (x t ω) i) T := by
  have h := glMatrix_leftGram_generatorIto B hB F hBa hind hcross hjoint M hMa hMc θ hMI E hE T
  filter_upwards [h] with ω hω
  intro hs
  obtain ⟨UT, DT, HT, hT⟩ := hs T le_rfl
  obtain ⟨U₀, D₀, H₀, h₀⟩ := hs 0 (zero_le : (0 : Time) ≤ T)
  have hI : timeIntegral (fun t => glGramGenerator θ E (M t ω)) T =
      timeIntegral (fun t => (2*θ + 2*(n : ℝ))*x t ω i + 4*finiteInteraction 0 (x t ω) i) T := by
    unfold timeIntegral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    have ht : r.toNNReal ≤ T := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal r hr.1] using hr.2
    obtain ⟨U, D, H, hD⟩ := hs r.toNNReal ht
    exact glGramGenerator_eq_spectral (M r.toNNReal ω) U (x r.toNNReal ω) i θ E D H hD
  simpa only [glGramCoordinates, hT.value, h₀.value, hI] using hω

end GLNSpde
