module

public import MatrixBougerol.HermitianForcingIntegral

/-!
# The literal variation-of-constants candidate

This module constructs and checks the regularity of the source candidate.
It also records the genuine canonical coordinate residual of its interior
forcing. The outer SDE calculation and equality in law are separate steps.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct

namespace MatrixBougerol.VariationProcess

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- Actual matrix diffusion of the interior integral, in source real coordinates. -/
noncomputable def interiorDiffusion (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (a : n × n × Bool) : ℝ≥0 → Ω → Matrix n n ℂ :=
  fun t ω => forcingDiffusion (M t ω) a

/-- Actual ordinary-time drift of the interior integral. -/
noncomputable def interiorDrift (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (μ : ℝ) : ℝ≥0 → Ω → Matrix n n ℂ := fun t ω => forcingDrift μ (M t ω)

lemma interiorDiffusion_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M) (a : n × n × Bool) :
    StronglyAdapted ℱ (interiorDiffusion M a) :=
  fun t => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t)

lemma interiorDiffusion_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (a : n × n × Bool) :
    ∀ᵐ ω ∂P, Continuous (fun t => interiorDiffusion M a t ω) :=
  hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc

omit [DecidableEq n] in
lemma interiorDrift_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M) (μ : ℝ) :
    StronglyAdapted ℱ (interiorDrift M μ) :=
  fun t => (continuous_forcingDrift μ).comp_stronglyMeasurable (hMa t)

omit [DecidableEq n] in
lemma interiorDrift_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (μ : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => interiorDrift M μ t ω) :=
  hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc

lemma interiorDiffusion_coordinate_adapted {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (a : n × n × Bool) (r : Bool) (i j : n) :
    StronglyAdapted ℱ (matrixEntryCoordinate (interiorDiffusion M a) r i j) :=
  entry_adapted ℱ _ (interiorDiffusion_adapted ℱ M hMa a) r i j

lemma interiorDiffusion_coordinate_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (a : n × n × Bool)
    (r : Bool) (i j : n) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate (interiorDiffusion M a) r i j t ω) :=
  entry_continuous _ (interiorDiffusion_continuous M hMc a) r i j

omit [DecidableEq n] in
lemma interiorDrift_coordinate_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (μ : ℝ) (r : Bool) (i j : n) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate (interiorDrift M μ) r i j t ω) :=
  entry_continuous _ (interiorDrift_continuous M hMc μ) r i j

section Source

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (X₀ : Matrix n n ℂ)

/-- X₀ plus the actual source interior forcing. -/
noncomputable def interiorProcess : ℝ≥0 → Ω → Matrix n n ℂ :=
  fun t ω => X₀ + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω

/-- The literal source variation candidate, on the entire original carrier. -/
noncomputable def variationProcess (K : ℝ≥0 → Ω → Matrix n n ℂ) :
    ℝ≥0 → Ω → Matrix n n ℂ :=
  fun t ω => K t ω * interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω * (K t ω)ᴴ

theorem interiorProcess_adapted :
    StronglyAdapted ℱ (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀) :=
  fun t => stronglyMeasurable_const.add
    ((sourceForcingIntegral_spec hB ℱ hBa hind M μ hMa hMc).1 t)

theorem interiorProcess_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t => interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω) :=
  (sourceForcingIntegral_spec hB ℱ hBa hind M μ hMa hMc).2.mono
    fun _ h => continuous_const.add h.1

theorem interiorProcess_spec (hX₀ : X₀.IsHermitian) :
    StronglyAdapted ℱ (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω) ∧
        interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ 0 ω = X₀ ∧
        ∀ t, (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω).IsHermitian :=
  sourceForcingIntegral_add_initial_spec hB ℱ hBa hind M μ hMa hMc X₀ hX₀

/-- The interior has its genuine canonical stochastic-integral residual,
simultaneously for all times and all real/imaginary matrix entries. -/
theorem interiorProcess_coordinate_residual :
    ∀ᵐ ω ∂P, ∀ (r : Bool) (i j : n) (T : ℝ≥0),
      matrixEntryCoordinate (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀) r i j T ω -
      matrixEntryCoordinate (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀) r i j 0 ω -
      (∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (interiorDrift M μ) r i j u.toNNReal ω) =
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (matrixEntryCoordinate (interiorDiffusion M a) r i j)
          (interiorDiffusion_coordinate_adapted ℱ M hMa a r i j)
          (interiorDiffusion_coordinate_continuous M hMc a r i j) T ω := by
  have he := forcingIntegral_coordinate_eq hB ℱ hBa hind
    (interiorDiffusion M) (interiorDrift M μ)
    (interiorDiffusion_adapted ℱ M hMa) (interiorDrift_adapted ℱ M hMa μ)
    (interiorDiffusion_continuous M hMc) (interiorDrift_continuous M hMc μ)
  filter_upwards [he, (sourceForcingIntegral_spec hB ℱ hBa hind M μ hMa hMc).2]
    with ω heω hYω
  intro r i j T
  have h : entry r i j (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω) =
      (∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (matrixEntryCoordinate (interiorDiffusion M a) r i j)
        (interiorDiffusion_coordinate_adapted ℱ M hMa a r i j)
        (interiorDiffusion_coordinate_continuous M hMc a r i j) T ω) +
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (interiorDrift M μ) r i j u.toNNReal ω :=
    heω T r i j
  cases r
  · change (X₀ i j + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω i j).re -
      (X₀ i j + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc 0 ω i j).re - _ = _
    rw [hYω.2.1]
    change (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω i j).re = _ at h
    simp only [Matrix.zero_apply, Complex.add_re, add_zero]
    linarith [h]
  · change (X₀ i j + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω i j).im -
      (X₀ i j + sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc 0 ω i j).im - _ = _
    rw [hYω.2.1]
    change (sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω i j).im = _ at h
    simp only [Matrix.zero_apply, Complex.add_im, add_zero]
    linarith [h]

/-- Fixed-time form directly consumable by the matrix process product rule. -/
theorem interiorProcess_coordinate_residual_ae (r : Bool) (i j : n) (T : ℝ≥0) :
    (fun ω => matrixEntryCoordinate (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀) r i j T ω -
      matrixEntryCoordinate (interiorProcess hB ℱ hBa hind M μ hMa hMc X₀) r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (interiorDrift M μ) r i j u.toNNReal ω) =ᵐ[P]
    fun ω => ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
      (matrixEntryCoordinate (interiorDiffusion M a) r i j)
      (interiorDiffusion_coordinate_adapted ℱ M hMa a r i j)
      (interiorDiffusion_coordinate_continuous M hMc a r i j) T ω :=
  (interiorProcess_coordinate_residual hB ℱ hBa hind M μ hMa hMc X₀).mono fun _ h => h r i j T

/-- Regularity and Hermiticity of the literal variation candidate. No inverse
relation or stochastic differential for M or K is assumed or claimed here. -/
theorem variationProcess_spec (hX₀ : X₀.IsHermitian)
    (K : ℝ≥0 → Ω → Matrix n n ℂ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (hK₀ : ∀ᵐ ω ∂P, K 0 ω = 1) :
    StronglyAdapted ℱ (variationProcess hB ℱ hBa hind M μ hMa hMc X₀ K) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => variationProcess hB ℱ hBa hind M μ hMa hMc X₀ K t ω) ∧
        variationProcess hB ℱ hBa hind M μ hMa hMc X₀ K 0 ω = X₀ ∧
        ∀ t, (variationProcess hB ℱ hBa hind M μ hMa hMc X₀ K t ω).IsHermitian := by
  obtain ⟨hAa, hA⟩ := interiorProcess_spec hB ℱ hBa hind M μ hMa hMc X₀ hX₀
  have hs : Continuous (fun Q : Matrix n n ℂ => Qᴴ) := continuous_id.matrix_conjTranspose
  refine ⟨fun t => ((hKa t).mul (hAa t)).mul (hs.comp_stronglyMeasurable (hKa t)), ?_⟩
  filter_upwards [hA, hKc, hK₀] with ω hAω hKω hK₀ω
  refine ⟨(hKω.mul hAω.1).mul hKω.matrix_conjTranspose, ?_, ?_⟩
  · change K 0 ω * _ * (K 0 ω)ᴴ = X₀
    rw [hK₀ω, hAω.2.1]
    simp
  · intro t
    exact Matrix.isHermitian_mul_mul_conjTranspose (K t ω) (hAω.2.2 t)

/-- An actual common all-time left-inverse relation identifies the literal
candidate with the exact inverse formula from equation (9). -/
theorem variationProcess_eq_inverse_formula (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1) :
    ∀ᵐ ω ∂P, ∀ t,
      variationProcess hB ℱ hBa hind M μ hMa hMc X₀ K t ω =
        (M t ω)⁻¹ * interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω * ((M t ω)⁻¹)ᴴ := by
  filter_upwards [hKM] with ω hω
  intro t
  exact congrArg (fun Q : Matrix n n ℂ =>
    Q * interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω * Qᴴ)
    (Matrix.inv_eq_left_inv (hω t)).symm

/-- Conjugating back recovers the actual interior, using the genuine inverse
relation rather than defining a surrogate inverse or a fallback process. -/
theorem variationProcess_recover_interior (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1) :
    ∀ᵐ ω ∂P, ∀ t,
      M t ω * variationProcess hB ℱ hBa hind M μ hMa hMc X₀ K t ω * (M t ω)ᴴ =
        interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω := by
  filter_upwards [hKM] with ω hω
  intro t
  have hMK : M t ω * K t ω = 1 := mul_eq_one_comm.mp (hω t)
  calc
    _ = (M t ω * K t ω) * interiorProcess hB ℱ hBa hind M μ hMa hMc X₀ t ω *
        (M t ω * K t ω)ᴴ := by
      simp only [variationProcess, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hMK]; simp

end Source

end MatrixBougerol.VariationProcess
