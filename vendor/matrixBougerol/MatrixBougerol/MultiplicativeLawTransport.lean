module

public import MatrixBougerol.GeneralSDELawTransport
public import MatrixBougerol.MatrixMultiplicativeUniqueness
public import MatrixBougerol.GeneralL2SDEUniqueness

/-! Cross-model laws of actual native multiplicative matrix SDE solutions.
All global coefficient bounds are derived from the literal right-multiplication
coordinates. No solution moments, inverse, or reversal premise is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MatrixMultiplicativeUniqueness MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.GeneralL2SDEUniqueness

namespace MatrixBougerol.MultiplicativeLawTransport

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def coordinateEquiv : (n × n × Bool) ≃ Fin (Fintype.card (n × n × Bool)) :=
  Fintype.equivFin _

noncomputable def unflatten (z : Fin (Fintype.card (n × n × Bool)) → ℝ) : n × n × Bool → ℝ :=
  fun c => z (coordinateEquiv c)

omit [DecidableEq n] in
lemma lipschitzWith_unflatten : LipschitzWith 1 (unflatten (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (z-w))).mpr
  intro c
  exact norm_le_pi_norm (z-w) _

noncomputable def flattenMatrix (M : Matrix n n ℂ) : Fin (Fintype.card (n × n × Bool)) → ℝ :=
  fun i => coordinatesOfMatrix M (coordinateEquiv.symm i)

omit [DecidableEq n] in
lemma continuous_flattenMatrix : Continuous (flattenMatrix (n := n)) := by
  apply continuous_pi
  intro i
  exact (continuous_apply (coordinateEquiv.symm i)).comp continuous_coordinatesOfMatrix

omit [DecidableEq n] in
lemma unflatten_flattenMatrix (M : Matrix n n ℂ) :
    unflatten (flattenMatrix M) = coordinatesOfMatrix M := by
  funext c
  simp only [unflatten, flattenMatrix, Equiv.symm_apply_apply]

noncomputable def flattenedDrift (ν : ℝ) (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) : ℝ :=
  driftCoordinates ν (unflatten z) (coordinateEquiv.symm i)

noncomputable def flattenedDiffusion (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i a : Fin (Fintype.card (n × n × Bool))) : ℝ :=
  diffusionCoordinates (coordinateEquiv.symm a) (unflatten z) (coordinateEquiv.symm i)

omit [DecidableEq n] in
lemma lipschitzWith_flattenedDrift (ν : ℝ) (i : Fin (Fintype.card (n × n × Bool))) :
    LipschitzWith ‖ν‖₊ (fun z => flattenedDrift (n := n) ν z i) := by
  have h := (LipschitzWith.eval (coordinateEquiv.symm i)).comp
    ((lipschitzWith_driftCoordinates ν).comp lipschitzWith_unflatten)
  simpa only [flattenedDrift, mul_one, one_mul, Function.comp_def] using h

lemma lipschitzWith_flattenedDiffusion (i a : Fin (Fintype.card (n × n × Bool))) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊ (fun z => flattenedDiffusion (n := n) z i a) := by
  simpa only [flattenedDiffusion, mul_one, Function.comp_def] using
    (lipschitzWith_diffusionCoordinate (coordinateEquiv.symm a) (coordinateEquiv.symm i)).comp
      lipschitzWith_unflatten

omit [DecidableEq n] in
lemma flattenedDrift_growth (ν : ℝ) (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) :
    ‖flattenedDrift (n := n) ν z i‖ ≤ (‖ν‖₊ : ℝ) * (1 + ‖z‖) := by
  simpa only [flattenedDrift, unflatten, driftCoordinates, Pi.smul_apply, smul_zero,
    Pi.zero_apply, norm_zero, nnnorm_zero, zero_add] using
    lipschitz_linearGrowth_bound _ (fun z => flattenedDrift (n := n) ν z i)
      ‖ν‖₊ (lipschitzWith_flattenedDrift ν i) z

lemma flattenedDiffusion_growth (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i a : Fin (Fintype.card (n × n × Bool))) :
    ‖flattenedDiffusion (n := n) z i a‖ ≤ (‖InverseAlgebra.noiseScale‖₊ : ℝ) * (1 + ‖z‖) := by
  have hz : flattenedDiffusion (n := n) 0 i a = 0 := by
    dsimp [flattenedDiffusion, diffusionCoordinates, unflatten]
    split_ifs <;> simp
  have h := lipschitz_linearGrowth_bound _ (fun z => flattenedDiffusion (n := n) z i a)
    ‖InverseAlgebra.noiseScale‖₊ (lipschitzWith_flattenedDiffusion i a) z
  simpa only [hz, nnnorm_zero, zero_add] using h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

/-- The native actual matrix residual is the actual finite-coordinate SDE.
This identifies its canonical integrals, rather than postulating coordinates. -/
theorem native_residual_to_flattened
    (hW : ∀ a, IsBrownianReal (W a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    let X := fun t ω => flattenMatrix (M t ω)
    let hXa := fun t => continuous_flattenMatrix.comp_stronglyMeasurable (hMa t)
    let hXc := hMc.mono fun _ h => continuous_flattenMatrix.comp h
    ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => flattenMatrix (1 : Matrix n n ℂ) i +
      (∫ u in Ioc (0 : ℝ) (T : ℝ), flattenedDrift ν (X u.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hW (coordinateEquiv.symm a)) ℱ (hWa (coordinateEquiv.symm a))
        (hind (coordinateEquiv.symm a)) (fun t ω => flattenedDiffusion (X t ω) i a)
        (fun t => (lipschitzWith_flattenedDiffusion i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (lipschitzWith_flattenedDiffusion i a).continuous.comp h) T ω := by
  dsimp only
  intro i T
  rcases hci : coordinateEquiv.symm i with ⟨p,q,r⟩
  have he := hMI r p q T
  rw [forwardIntegral_coordinates W hW ℱ hWa hind M hMa hMc r p q] at he
  filter_upwards [he, hM0] with ω hr hzero
  have hd : (fun u : ℝ => flattenedDrift ν (flattenMatrix (M u.toNNReal ω)) i) =
      fun u => matrixEntryCoordinate (fun t ω => ν • M t ω) r p q u.toNNReal ω := by
    funext u
    rw [flattenedDrift, unflatten_flattenMatrix, hci]
    cases r <;> simp [driftCoordinates, coordinatesOfMatrix, matrixEntryCoordinate, ComplexItoProduct.complexCoordinate, Complex.real_smul]
  have hs : (∑ a, continuousLocalIto (hW (coordinateEquiv.symm a)) ℱ (hWa (coordinateEquiv.symm a))
      (hind (coordinateEquiv.symm a)) (fun t ω => flattenedDiffusion (flattenMatrix (M t ω)) i a)
      (fun t => (lipschitzWith_flattenedDiffusion i a).continuous.comp_stronglyMeasurable
        (continuous_flattenMatrix.comp_stronglyMeasurable (hMa t)))
      ((hMc.mono fun _ h => continuous_flattenMatrix.comp h).mono fun _ h =>
        (lipschitzWith_flattenedDiffusion i a).continuous.comp h) T ω) =
      ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hind a)
        (fun t ω => diffusionCoordinates a (coordinatesOfMatrix (M t ω)) (p,q,r))
        (fun t => (lipschitzWith_diffusionCoordinate a (p,q,r)).continuous.comp_stronglyMeasurable
          (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)))
        (hMc.mono fun _ h => (lipschitzWith_diffusionCoordinate a (p,q,r)).continuous.comp
          (continuous_coordinatesOfMatrix.comp h)) T ω := by
    rw [← (coordinateEquiv (n := n)).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp only [flattenedDiffusion, unflatten_flattenMatrix, hci]
  rw [hd, hs]
  have h0 : matrixEntryCoordinate M r p q 0 ω = flattenMatrix (1 : Matrix n n ℂ) i := by
    simp only [flattenMatrix, hci]
    change coordinatesOfMatrix (M 0 ω) (p,q,r) = _
    rw [hzero]
  change coordinatesOfMatrix (M T ω) (p,q,r) - coordinatesOfMatrix (M 0 ω) (p,q,r) - _ = _ at hr
  change coordinatesOfMatrix (M T ω) (coordinateEquiv.symm i) = _
  rw [hci]
  change coordinatesOfMatrix (M 0 ω) (p,q,r) = _ at h0
  linarith only [hr, h0]

/-- Actual native multiplicative solutions at arbitrary real drift have
identical whole-path laws, jointly with every original Brownian coordinate.
No moment bound or inverse is assumed for either supplied solution. -/
theorem multiplicative_solution_joint_identDistrib
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (hWi : iIndepFun (fun a ω t => W a t ω) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω - W a s ω) (fun ω => W b t ω - W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω - W a s ω, W b t ω - W b s ω)) inferInstance) (ℱ s) P)
    (V : (n × n × Bool) → ℝ≥0 → Ω' → ℝ) (hV : ∀ a, IsBrownianReal (V a) Q)
    (𝒢 : Filtration ℝ≥0 mΩ') (hVa : ∀ a, StronglyAdapted 𝒢 (V a))
    (hinc : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => V a t ω - V a s ω) inferInstance) (𝒢 s) Q)
    (hVi : iIndepFun (fun a ω t => V a t ω) Q)
    (hcrossV : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => V a t ω - V a s ω) (fun ω => V b t ω - V b s ω) Q)
    (hjointV : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (V a t ω - V a s ω, V b t ω - V b s ω)) inferInstance) (𝒢 s) Q)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (N : ℝ≥0 → Ω' → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hNa : StronglyAdapted 𝒢 N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂Q, Continuous (fun t => N t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1) (hN0 : ∀ᵐ ω ∂Q, N 0 ω = 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (hNI : ∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω - matrixEntryCoordinate N r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[Q]
      matrixIntegralValue V hV 𝒢 hVa hinc forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) :
    IdentDistrib
      (fun ω => ((fun t => M t ω), (fun p : (n × n × Bool) × ℝ≥0 => W p.1 p.2 ω)))
      (fun ω => ((fun t => N t ω), (fun p : (n × n × Bool) × ℝ≥0 => V p.1 p.2 ω))) P Q := by
  let e := coordinateEquiv (n := n)
  have hMa' : StronglyAdapted ℱ (fun t ω => flattenMatrix (M t ω)) :=
    fun t => continuous_flattenMatrix.comp_stronglyMeasurable (hMa t)
  have hNa' : StronglyAdapted 𝒢 (fun t ω => flattenMatrix (N t ω)) :=
    fun t => continuous_flattenMatrix.comp_stronglyMeasurable (hNa t)
  have hMc' := hMc.mono fun _ h => continuous_flattenMatrix.comp h
  have hNc' := hNc.mono fun _ h => continuous_flattenMatrix.comp h
  have hlaw := GeneralSDELawTransport.globally_lipschitz_solution_joint_identDistrib
    (Fintype.card (n × n × Bool)) (Fintype.card (n × n × Bool))
    (fun a => W (e.symm a)) (fun a => hW (e.symm a)) ℱ (fun a => hWa (e.symm a))
    (fun a => hind (e.symm a)) (iIndepFun.precomp e.symm.injective hWi)
    (fun a b hab => hcross (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h)))
    (fun a b hab => hjoint (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h)))
    (fun a => V (e.symm a)) (fun a => hV (e.symm a)) 𝒢 (fun a => hVa (e.symm a))
    (fun a => hinc (e.symm a)) (iIndepFun.precomp e.symm.injective hVi)
    (fun a b hab => hcrossV (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h)))
    (fun a b hab => hjointV (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h)))
    (flattenedDrift ν) flattenedDiffusion ‖ν‖₊ ‖InverseAlgebra.noiseScale‖₊
    ‖ν‖₊ ‖InverseAlgebra.noiseScale‖₊ (lipschitzWith_flattenedDrift ν)
    lipschitzWith_flattenedDiffusion (flattenedDrift_growth ν) flattenedDiffusion_growth
    (flattenMatrix (1 : Matrix n n ℂ))
    (fun t ω => flattenMatrix (M t ω)) (fun t ω => flattenMatrix (N t ω))
    hMa' hNa' hMc' hNc'
    (native_residual_to_flattened hW ℱ hWa hind ν M hMa hMc hM0 hMI)
    (native_residual_to_flattened hV 𝒢 hVa hinc ν N hNa hNc hN0 hNI)
  let D := fun z : (ℝ≥0 → Fin (Fintype.card (n × n × Bool)) → ℝ) ×
      ((Fin (Fintype.card (n × n × Bool)) × ℝ≥0) → ℝ) =>
    ((fun t => matrixOfCoordinates (unflatten (z.1 t))),
      (fun p : (n × n × Bool) × ℝ≥0 => z.2 (e p.1, p.2)))
  have hm : Measurable D := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro t
      exact (continuous_matrixOfCoordinates.comp lipschitzWith_unflatten.continuous).measurable.comp
        ((measurable_pi_apply t).comp measurable_fst)
    · exact Measurable.of_eval fun p => (measurable_pi_apply _).comp measurable_snd
  convert hlaw.comp hm using 1 <;> funext ω <;> apply Prod.ext
  · funext t
    simp only [Function.comp_def, D, unflatten_flattenMatrix, matrixOfCoordinates_coordinatesOfMatrix]
  · funext p
    simp only [Function.comp_def, D, e, Equiv.symm_apply_apply]
  · funext t
    simp only [Function.comp_def, D, unflatten_flattenMatrix, matrixOfCoordinates_coordinatesOfMatrix]
  · funext p
    simp only [Function.comp_def, D, e, Equiv.symm_apply_apply]

/-- The same actual native law theorem in the driver natural filtrations.
All individual and mixed increment/past conditions are derived internally
from the given independent Brownian coordinate paths. -/
theorem natural_multiplicative_solution_joint_identDistrib
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (hWi : iIndepFun (fun a ω t => W a t ω) P)
    (V : (n × n × Bool) → ℝ≥0 → Ω' → ℝ) (hV : ∀ a, IsBrownianReal (V a) Q)
    (mV : ∀ a t, Measurable (V a t)) (hVi : iIndepFun (fun a ω t => V a t ω) Q)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (N : ℝ≥0 → Ω' → Matrix n n ℂ)
    (hMa : StronglyAdapted (FiniteBrownianFiltration.naturalFiltration mW) M)
    (hNa : StronglyAdapted (FiniteBrownianFiltration.naturalFiltration mV) N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂Q, Continuous (fun t => N t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1) (hN0 : ∀ᵐ ω ∂Q, N 0 ω = 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW (FiniteBrownianFiltration.naturalFiltration mW)
        (FiniteBrownianFiltration.stronglyAdapted_coordinate mW)
        (fun a _s _t hst => FiniteBrownianFiltration.coordinate_increment_indep_past
          (fun a => (hW a).toIsPreBrownianReal) mW hWi a hst)
        forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (hNI : ∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω - matrixEntryCoordinate N r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[Q]
      matrixIntegralValue V hV (FiniteBrownianFiltration.naturalFiltration mV)
        (FiniteBrownianFiltration.stronglyAdapted_coordinate mV)
        (fun a _s _t hst => FiniteBrownianFiltration.coordinate_increment_indep_past
          (fun a => (hV a).toIsPreBrownianReal) mV hVi a hst)
        forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) :
    IdentDistrib
      (fun ω => ((fun t => M t ω), (fun p : (n × n × Bool) × ℝ≥0 => W p.1 p.2 ω)))
      (fun ω => ((fun t => N t ω), (fun p : (n × n × Bool) × ℝ≥0 => V p.1 p.2 ω))) P Q := by
  exact multiplicative_solution_joint_identDistrib W hW (FiniteBrownianFiltration.naturalFiltration mW)
    (FiniteBrownianFiltration.stronglyAdapted_coordinate mW)
    (fun a _s _t hst => FiniteBrownianFiltration.coordinate_increment_indep_past
      (fun a => (hW a).toIsPreBrownianReal) mW hWi a hst) hWi
    (fun a b hab s t _ => FiniteBrownianFiltration.distinct_increment_indepFun hWi a b hab s t)
    (fun a b _ _s _t hst => FiniteBrownianFiltration.pair_increment_indep_past
      (fun a => (hW a).toIsPreBrownianReal) mW hWi a b hst)
    V hV (FiniteBrownianFiltration.naturalFiltration mV)
    (FiniteBrownianFiltration.stronglyAdapted_coordinate mV)
    (fun a _s _t hst => FiniteBrownianFiltration.coordinate_increment_indep_past
      (fun a => (hV a).toIsPreBrownianReal) mV hVi a hst) hVi
    (fun a b hab s t _ => FiniteBrownianFiltration.distinct_increment_indepFun hVi a b hab s t)
    (fun a b _ _s _t hst => FiniteBrownianFiltration.pair_increment_indep_past
      (fun a => (hV a).toIsPreBrownianReal) mV hVi a b hst)
    ν M N hMa hNa hMc hNc hM0 hN0 hMI hNI

end MatrixBougerol.MultiplicativeLawTransport
