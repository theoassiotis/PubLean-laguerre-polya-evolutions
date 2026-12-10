module

public import GLNSpde.Finite.MatrixGLCanonical
public import MatrixBougerol.MultiplicativeLawTransport
import Mathlib.Tactic.Ring

/-! Checked law uniqueness for the receiving GL matrix equation, by the
pinned arbitrary-initial globally Lipschitz finite-vector law theorem. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeLawTransport
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.ContinuousMatrixItoProduct

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

local instance lawMatrixSecondCountable (n : ℕ) : SecondCountableTopology (ComplexMatrix n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

local instance lawMatrixPseudoMetrizable (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (ComplexMatrix n) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))

noncomputable def paperFlatDiffusion {n : ℕ}
    (z : Fin (Fintype.card (MatrixDriver n)) → ℝ)
    (i a : Fin (Fintype.card (MatrixDriver n))) : ℝ :=
  MatrixBougerol.InverseAlgebra.noiseScale⁻¹ * flattenedDiffusion (n := Fin n) z i a

private theorem noiseScale_ne_zero : MatrixBougerol.InverseAlgebra.noiseScale ≠ 0 := by
  unfold MatrixBougerol.InverseAlgebra.noiseScale
  positivity

private theorem nativeCoordinate_paper {n : ℕ} (a c : MatrixDriver n) (M : ComplexMatrix n) :
    diffusionCoordinates a (coordinatesOfMatrix M) c =
      MatrixBougerol.InverseAlgebra.noiseScale * coordinatesOfMatrix (glMatrixDiffusion a M) c := by
  have he := congrArg (fun V : ComplexMatrix n => coordinatesOfMatrix V c)
    (matrixOfCoordinates_diffusion a (coordinatesOfMatrix M))
  rw [coordinatesOfMatrix_matrixOfCoordinates, matrixOfCoordinates_coordinatesOfMatrix] at he
  rcases c with ⟨i,j,r⟩
  cases r <;> simpa [coordinatesOfMatrix, Matrix.smul_apply, Complex.real_smul, glMatrixDiffusion] using he

theorem paperFlatDiffusion_flattenMatrix {n : ℕ} (M : ComplexMatrix n)
    (i a : Fin (Fintype.card (MatrixDriver n))) :
    paperFlatDiffusion (flattenMatrix M) i a =
      coordinatesOfMatrix (glMatrixDiffusion (coordinateEquiv.symm a) M) (coordinateEquiv.symm i) := by
  simp only [paperFlatDiffusion, flattenedDiffusion, unflatten_flattenMatrix, nativeCoordinate_paper]
  rw [← mul_assoc, inv_mul_cancel₀ noiseScale_ne_zero, one_mul]

/-- The exact paper coefficient is globally Lipschitz; the native noise
normalization is removed by a proved scalar coefficient bridge. -/
theorem lipschitzWith_paperFlatDiffusion {n : ℕ} (i a : Fin (Fintype.card (MatrixDriver n))) :
    LipschitzWith (‖MatrixBougerol.InverseAlgebra.noiseScale⁻¹‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊)
      (fun z => paperFlatDiffusion z i a) := by
  simpa only [paperFlatDiffusion, Function.comp_def, smul_eq_mul] using
    (lipschitzWith_smul (β := ℝ) MatrixBougerol.InverseAlgebra.noiseScale⁻¹).comp
      (lipschitzWith_flattenedDiffusion (n := Fin n) i a)

/-- Exact linear growth bound for the paper coefficient. -/
theorem paperFlatDiffusion_growth {n : ℕ} (z : Fin (Fintype.card (MatrixDriver n)) → ℝ)
    (i a : Fin (Fintype.card (MatrixDriver n))) :
    ‖paperFlatDiffusion z i a‖ ≤
      ((‖MatrixBougerol.InverseAlgebra.noiseScale⁻¹‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊ : ℝ≥0) : ℝ) *
        (1 + ‖z‖) := by
  have hz : paperFlatDiffusion (n := n) 0 i a = 0 := by
    simp [paperFlatDiffusion, flattenedDiffusion, diffusionCoordinates, unflatten]
  simpa only [hz, nnnorm_zero, zero_add] using
    MatrixBougerol.GeneralL2SDEUniqueness.lipschitz_linearGrowth_bound _
      (fun z => paperFlatDiffusion z i a)
      (‖MatrixBougerol.InverseAlgebra.noiseScale⁻¹‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊)
      (lipschitzWith_paperFlatDiffusion i a) z

/-- The receiving dyadic matrix equation is exactly the flattened canonical
finite SDE with arbitrary deterministic initial matrix. -/
theorem paper_residual_to_flattened {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (θ : ℝ) (A : ComplexMatrix n) (M : Process Ω (ComplexMatrix n))
    (hMa : StronglyAdapted F M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = A)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) :
    let X := fun t ω => flattenMatrix (M t ω)
    let hXa := fun t => continuous_flattenMatrix.comp_stronglyMeasurable (hMa t)
    let hXc := hMc.mono fun _ h => continuous_flattenMatrix.comp h
    ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => flattenMatrix A i +
      (∫ u in Ioc (0 : ℝ) (T : ℝ), flattenedDrift θ (X u.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB (coordinateEquiv.symm a)) F (hBa (coordinateEquiv.symm a))
        (hind (coordinateEquiv.symm a)) (fun t ω => paperFlatDiffusion (X t ω) i a)
        (fun t => (lipschitzWith_paperFlatDiffusion i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (lipschitzWith_paperFlatDiffusion i a).continuous.comp h) T ω := by
  dsimp only
  intro i T
  rcases hci : coordinateEquiv.symm i with ⟨p,q,r⟩
  have he := rawGLMatrix_canonical B hB F hBa hind M hMa hMc θ hMI r p q T
  unfold MatrixBougerol.VariationIto.coordinateItoSum at he
  filter_upwards [he, hM0] with ω hr hzero
  have hd : (fun u : ℝ => flattenedDrift θ (flattenMatrix (M u.toNNReal ω)) i) =
      fun u => matrixEntryCoordinate (fun t ω => (θ : ℂ) • M t ω) r p q u.toNNReal ω := by
    funext u
    rw [flattenedDrift, unflatten_flattenMatrix, hci]
    cases r <;> simp [driftCoordinates, coordinatesOfMatrix, matrixEntryCoordinate,
      MatrixBougerol.ComplexItoProduct.complexCoordinate, Matrix.smul_apply, smul_eq_mul]
  have hs : (∑ a, continuousLocalIto (hB (coordinateEquiv.symm a)) F (hBa (coordinateEquiv.symm a))
      (hind (coordinateEquiv.symm a)) (fun t ω => paperFlatDiffusion (flattenMatrix (M t ω)) i a)
      (fun t => (lipschitzWith_paperFlatDiffusion i a).continuous.comp_stronglyMeasurable
        (continuous_flattenMatrix.comp_stronglyMeasurable (hMa t)))
      ((hMc.mono fun _ h => continuous_flattenMatrix.comp h).mono fun _ h =>
        (lipschitzWith_paperFlatDiffusion i a).continuous.comp h) T ω) =
      ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a)
        (matrixEntryCoordinate (fun t ω => glMatrixDiffusion a (M t ω)) r p q)
        (matrixEntryCoordinate_adapted F _ (glMatrixDiffusion_adapted F M hMa a) r p q)
        (matrixEntryCoordinate_continuous _ (glMatrixDiffusion_continuous M hMc a) r p q) T ω := by
    rw [← (coordinateEquiv (n := Fin n)).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    apply congrFun (congrFun (continuousLocalIto_eq_of_integrand_eq (hB (coordinateEquiv.symm a)) F
      (hBa (coordinateEquiv.symm a)) (hind (coordinateEquiv.symm a))
      _ _ _ _ _ _ ?_) T) ω
    funext t ω
    rw [paperFlatDiffusion_flattenMatrix, hci]
    rfl
  rw [hd, hs]
  have h0 : matrixEntryCoordinate M r p q 0 ω = flattenMatrix A i := by
    simp only [flattenMatrix, hci]
    change coordinatesOfMatrix (M 0 ω) (p,q,r) = _
    rw [hzero]
  change coordinatesOfMatrix (M T ω) (p,q,r) - coordinatesOfMatrix (M 0 ω) (p,q,r) - _ = _ at hr
  change coordinatesOfMatrix (M T ω) (coordinateEquiv.symm i) = _
  rw [hci]
  change coordinatesOfMatrix (M 0 ω) (p,q,r) = _ at h0
  linarith only [hr, h0]

private theorem matrixPathMeasure_eq_of_raw {n : ℕ}
    (μ ν : Measure (Path (ComplexMatrix n)))
    (h : μ.map (fun p : Path (ComplexMatrix n) => (fun t => p t)) =
      ν.map (fun p : Path (ComplexMatrix n) => (fun t => p t))) : μ = ν := by
  let E := fun p : Path (ComplexMatrix n) => (fun t => p t)
  have hE : Measurable E := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hm : (inferInstance : MeasurableSpace (Path (ComplexMatrix n))) =
      MeasurableSpace.comap E inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, E, Function.comp_def]
  apply Measure.ext
  intro A hA
  have hA' : @MeasurableSet _ (MeasurableSpace.comap E inferInstance) A :=
    Eq.mp (congrArg (fun m => @MeasurableSet _ m A) hm) hA
  rcases hA' with ⟨S, hS, rfl⟩
  rw [← Measure.map_apply hE hS, ← Measure.map_apply hE hS]
  exact congrArg (fun ρ : Measure (Time → ComplexMatrix n) => ρ S) h




theorem glMatrix_law_unique {n : ℕ} {θ : ℝ} (A : ComplexMatrix n)
    {μ ν : PathLaw (ComplexMatrix n)}
    (hμ0 : startsAt μ A) (hμ : solvesGLMatrix θ μ)
    (hν0 : startsAt ν A) (hν : solvesGLMatrix θ ν) : μ = ν := by
  rcases hμ with ⟨Ω, m, P, F, Y, B, hY, hmapY, hYa, hB, _, hYI⟩
  rcases hν with ⟨Ω', m', Q, F', Z, C, hZ, hmapZ, hZa, hC, _, hZI⟩
  have hYsa : StronglyAdapted F (fun t ω => Y ω t) := fun t => (hYa t).stronglyMeasurable
  have hZsa : StronglyAdapted F' (fun t ω => Z ω t) := fun t => (hZa t).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => Y ω t) :=
    Eventually.of_forall fun ω => (Y ω).continuous
  have hZc : ∀ᵐ ω ∂(Q : Measure Ω'), Continuous (fun t => Z ω t) :=
    Eventually.of_forall fun ω => (Z ω).continuous
  have hY0 : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = A := by
    change ∀ᵐ p ∂(μ : Measure (Path (ComplexMatrix n))), p 0 = A at hμ0
    rw [← hmapY, ae_map_iff hY.aemeasurable] at hμ0
    · exact hμ0
    · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  have hZ0 : ∀ᵐ ω ∂(Q : Measure Ω'), Z ω 0 = A := by
    change ∀ᵐ p ∂(ν : Measure (Path (ComplexMatrix n))), p 0 = A at hν0
    rw [← hmapZ, ae_map_iff hZ.aemeasurable] at hν0
    · exact hν0
    · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  have hYR (i j) (T : Time) : TendstoInMeasure (P : Measure Ω)
      (fun q => rawGLMatrixItoSum (fun t ω => Y ω t) (fun a t ω => B a ω t) i j T q) atTop
      (fun ω => Y ω T i j - Y ω 0 i j - timeIntegral (fun t => (θ : ℂ) * Y ω t i j) T) :=
    (hYI i j T).congr (fun q => Eventually.of_forall fun ω =>
      (rawGLMatrixItoSum_eq Y B i j T q ω).symm) EventuallyEq.rfl
  have hZR (i j) (T : Time) : TendstoInMeasure (Q : Measure Ω')
      (fun q => rawGLMatrixItoSum (fun t ω => Z ω t) (fun a t ω => C a ω t) i j T q) atTop
      (fun ω => Z ω T i j - Z ω 0 i j - timeIntegral (fun t => (θ : ℂ) * Z ω t i j) T) :=
    (hZI i j T).congr (fun q => Eventually.of_forall fun ω =>
      (rawGLMatrixItoSum_eq Z C i j T q ω).symm) EventuallyEq.rfl
  let e := coordinateEquiv (n := Fin n)
  have hBi : iIndepFun (fun a ω t => B a ω t) (P : Measure Ω) :=
    hB.2.1.comp (fun _ p t => p t)
      (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  have hCi : iIndepFun (fun a ω t => C a ω t) (Q : Measure Ω') :=
    hC.2.1.comp (fun _ p t => p t)
      (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  have hlaw := MatrixBougerol.GeneralSDELawTransport.globally_lipschitz_solution_joint_identDistrib
    (Fintype.card (MatrixDriver n)) (Fintype.card (MatrixDriver n))
    (fun a t ω => B (e.symm a) ω t) (fun a => hB.2.2.1 (e.symm a)) F
    (fun a => isBrownianFamily_stronglyAdapted hB (e.symm a))
    (fun a => isBrownianFamily_increment_indep hB (e.symm a))
    (iIndepFun.precomp e.symm.injective hBi)
    (fun a b hab s t _ => isBrownianFamily_cross_increment_indep hB
      (fun h => hab (e.symm.injective h)) s t)
    (fun a b _ s t hst => isBrownianFamily_joint_increment_indep hB (e.symm a) (e.symm b) s t hst)
    (fun a t ω => C (e.symm a) ω t) (fun a => hC.2.2.1 (e.symm a)) F'
    (fun a => isBrownianFamily_stronglyAdapted hC (e.symm a))
    (fun a => isBrownianFamily_increment_indep hC (e.symm a))
    (iIndepFun.precomp e.symm.injective hCi)
    (fun a b hab s t _ => isBrownianFamily_cross_increment_indep hC
      (fun h => hab (e.symm.injective h)) s t)
    (fun a b _ s t hst => isBrownianFamily_joint_increment_indep hC (e.symm a) (e.symm b) s t hst)
    (flattenedDrift θ) paperFlatDiffusion ‖θ‖₊
    (‖MatrixBougerol.InverseAlgebra.noiseScale⁻¹‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊) ‖θ‖₊
    (‖MatrixBougerol.InverseAlgebra.noiseScale⁻¹‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊)
    (lipschitzWith_flattenedDrift θ) lipschitzWith_paperFlatDiffusion
    (flattenedDrift_growth θ) paperFlatDiffusion_growth (flattenMatrix A)
    (fun t ω => flattenMatrix (Y ω t)) (fun t ω => flattenMatrix (Z ω t))
    (fun t => continuous_flattenMatrix.comp_stronglyMeasurable (hYsa t))
    (fun t => continuous_flattenMatrix.comp_stronglyMeasurable (hZsa t))
    (hYc.mono fun _ hc => continuous_flattenMatrix.comp hc)
    (hZc.mono fun _ hc => continuous_flattenMatrix.comp hc)
    (paper_residual_to_flattened (fun a t ω => B a ω t) hB.2.2.1 F
      (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
      θ A (fun t ω => Y ω t) hYsa hYc hY0 hYR)
    (paper_residual_to_flattened (fun a t ω => C a ω t) hC.2.2.1 F'
      (isBrownianFamily_stronglyAdapted hC) (isBrownianFamily_increment_indep hC)
      θ A (fun t ω => Z ω t) hZsa hZc hZ0 hZR)
  have hf := hlaw.comp measurable_fst
  let D := fun f : Time → Fin (Fintype.card (MatrixDriver n)) → ℝ =>
    fun t => matrixOfCoordinates (unflatten (f t))
  have hD : Measurable D := Measurable.of_eval fun t =>
    (MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates.comp
      lipschitzWith_unflatten.continuous).measurable.comp (measurable_pi_apply t)
  have hraw : IdentDistrib (fun ω t => Y ω t) (fun ω t => Z ω t) (P : Measure Ω) (Q : Measure Ω') := by
    simpa only [D, Function.comp_def, unflatten_flattenMatrix, matrixOfCoordinates_coordinatesOfMatrix] using hf.comp hD
  have hE : Measurable (fun p : Path (ComplexMatrix n) => (fun t => p t)) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hm : (μ : Measure (Path (ComplexMatrix n))) = (ν : Measure (Path (ComplexMatrix n))) := by
    apply matrixPathMeasure_eq_of_raw
    calc
      _ = (P : Measure Ω).map (fun ω t => Y ω t) := by rw [← hmapY, Measure.map_map hE hY]; rfl
      _ = (Q : Measure Ω').map (fun ω t => Z ω t) := hraw.map_eq
      _ = _ := by rw [← hmapZ, Measure.map_map hE hZ]; rfl
  exact Subtype.ext hm



theorem exists_unique_glMatrix_law (n : ℕ) (θ : ℝ) (A : ComplexMatrix n) (hA : IsUnit A) :
    ∃! μ : PathLaw (ComplexMatrix n), startsAt μ A ∧ solvesGLMatrix θ μ := by
  obtain ⟨μ, hμ0, hμ⟩ := exists_glMatrix_law n θ A hA
  exact ⟨μ, ⟨hμ0, hμ⟩, fun ν hν => glMatrix_law_unique A hν.1 hν.2 hμ0 hμ⟩



theorem glMatrix_initial_law_characterization (n : ℕ) (θ : ℝ) (A : ComplexMatrix n) (hA : IsUnit A) :
    ∃ μ : PathLaw (ComplexMatrix n),
      ∀ ν, (startsAt ν A ∧ solvesGLMatrix θ ν) ↔ ν = μ := by
  obtain ⟨μ, hμ, huniq⟩ := exists_unique_glMatrix_law n θ A hA
  refine ⟨μ, fun ν => ⟨fun hν => huniq ν hν, ?_⟩⟩
  intro hν
  subst ν
  exact hμ

end GLNSpde
