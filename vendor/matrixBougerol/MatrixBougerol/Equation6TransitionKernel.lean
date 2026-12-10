module

public import MatrixBougerol.GeneralSDETransitionKernel
public import MatrixBougerol.Equation6LocalUniqueness
public import CauchyMoments.HermitianCoordinates
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Actual equation-(6) fixed-time kernels on the Hua–Pickrell Hermitian
state space. No invariant-measure or semigroup assertion is made. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal CauchyMoments
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.MatrixItoProduct MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.GeneralSDETransitionLaw MatrixBougerol.GeneralSDEInitialStability
open MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.Equation6TransitionKernel

/-- The continuous Hermitian projection, valued in the actual density state space. -/
noncomputable def hermitianProjectionState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    HermitianMatrix N := ⟨hermitianProjection A, (hermitianProjection_isHermitian A).isSelfAdjoint⟩

lemma continuous_hermitianProjectionState (N : ℕ) : Continuous (hermitianProjectionState (N := N)) :=
  (projectionLinear (n := Fin N)).continuous.subtype_mk _

lemma hermitianProjectionState_eq {N : ℕ} (H : HermitianMatrix N) :
    hermitianProjectionState (H : Matrix (Fin N) (Fin N) ℂ) = H := by
  apply Subtype.ext
  exact hermitianProjection_eq _ H.isHermitian

noncomputable def decodeState {N : ℕ}
    (z : Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ) : HermitianMatrix N :=
  hermitianProjectionState (projectedMatrix (unflatten z))

lemma continuous_decodeState (N : ℕ) : Continuous (decodeState (N := N)) :=
  (continuous_hermitianProjectionState N).comp
    ((projectedMatrix (n := Fin N)).continuous.comp lipschitzWith_unflatten.continuous)

lemma decodeState_flattenMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    decodeState (flattenMatrixLinear A) = hermitianProjectionState A := by
  apply Subtype.ext
  change hermitianProjection (projectedMatrix (unflatten (flattenMatrixLinear A))) = hermitianProjection A
  rw [unflatten_flattenMatrix]
  change hermitianProjection (hermitianProjection (matrixOfCoordinates (coordinatesOfMatrix A))) = _
  rw [matrixOfCoordinates_coordinatesOfMatrix, hermitianProjection_eq _ (hermitianProjection_isHermitian A)]

/-- Literal Hermitian-valued push-forward law of the source process. -/
noncomputable def hermitianLawAt {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ) (T : ℝ≥0) :
    ProbabilityMeasure (HermitianMatrix N) :=
  ⟨P.map (fun ω => hermitianProjectionState (X T ω)), inferInstance⟩

/-- Closed source construction of the actual weakly continuous fixed-time
Markov kernels on the Hermitian state space, for every complex parameter. -/
theorem exists_equation6_transition_kernels
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv
    ∃ X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hXa : ∀ H, StronglyAdapted ℱ (X H),
    ∃ hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω),
      (∀ H t ω, (X H t ω).IsHermitian) ∧
      (∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)) ∧
      (∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
        matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum hB ℱ hBa hind (X H) (hXa H) (hXc H) r i j T) ∧
      ∃ κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N),
        (∀ T, IsMarkovKernel (κ T)) ∧
        (∀ T H, κ T H = P.map (fun ω => hermitianProjectionState (X H T ω))) ∧
        ∀ T, Continuous (fun H => hermitianLawAt (P := P) (X H) T) := by
  classical
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv
  have hex (H : HermitianMatrix N) :
      ∃ X : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
      ∃ hXa : StronglyAdapted ℱ X,
      ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
      (∀ t ω, (X t ω).IsHermitian) ∧ (X 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)) ∧
      ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
        matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum hB ℱ hBa hind X hXa hXc r i j T := by
    obtain ⟨X,hXa,hXc,hPa,hPc,hXH,hX0,_hX2,_hcap,hXI⟩ :=
      exists_equation6_l2_solution B hB ℱ hBa hind s H H.isHermitian
    refine ⟨X,hXa,hXc,hXH,hX0,fun r i j T => ?_⟩
    have hp := paper_equation6ItoSum_eq hB ℱ hBa hind X hXa hXc
      (Eventually.of_forall fun ω t => hXH t ω) hPa hPc
    filter_upwards [hXI,hp] with ω hi hp
    exact (hi T r i j).trans (hp T r i j)
  choose X hXa hXc hXH hX0 hXI using hex
  let d := Fintype.card (Fin N × Fin N × Bool)
  let BF := fun a => B (coordinateEquiv.symm a)
  let hBF := fun a => hB (coordinateEquiv.symm a)
  let hBFa := fun a => hBa (coordinateEquiv.symm a)
  let hindF := fun a => hind (coordinateEquiv.symm a)
  have hcrossF a c (hac : a ≠ c) u v (_huv : u ≤ v) :
      IndepFun (fun ω => BF a v ω-BF a u ω) (fun ω => BF c v ω-BF c u ω) P :=
    distinct_increment_indepFun hpath _ _
      (fun he => hac ((coordinateEquiv (n := Fin N)).symm.injective he)) u v
  have hjointF a c (_hac : a ≠ c) u v (huv : u ≤ v) : Indep (MeasurableSpace.comap
      (fun ω => (BF a v ω-BF a u ω,BF c v ω-BF c u ω)) inferInstance) (ℱ u) P :=
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath _ _ huv
  let FX := fun H t ω => flattenMatrixLinear (X H t ω)
  have hFa H : StronglyAdapted ℱ (FX H) := fun t =>
    (flattenMatrixLinear (n := Fin N)).continuous.comp_stronglyMeasurable (hXa H t)
  have hFc H : ∀ᵐ ω ∂P, Continuous (fun t => FX H t ω) := (hXc H).mono fun _ hc =>
    (flattenMatrixLinear (n := Fin N)).continuous.comp hc
  have hFeq (H : HermitianMatrix N) := source_residual_to_flattened hB ℱ hBa hind s H (X H) (hXa H) (hXc H)
    (Eventually.of_forall fun ω t => hXH H t ω) (hX0 H) (hXI H)
  have hcont T : Continuous (fun H => lawAt (P := P) (FX H) T) := by
    apply continuous_iff_seqContinuous.mpr
    intro Hs H hH
    have hm (H : HermitianMatrix N) := globally_lipschitz_solution_uniformL2 d d BF hBF ℱ hBFa hindF hcrossF hjointF
      (flattenedDrift s) flattenedDiffusion (driftLipschitz s) diffusionLipschitz
      (lipschitzWith_flattenedDrift s) lipschitzWith_flattenedDiffusion
      (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) (FX H) (hFa H) (hFc H) (hFeq H)
    have hbnd k := globally_lipschitz_initial_stability d d BF hBF ℱ hBFa hindF hcrossF hjointF
      (flattenedDrift s) flattenedDiffusion (driftLipschitz s) diffusionLipschitz
      (lipschitzWith_flattenedDrift s) lipschitzWith_flattenedDiffusion
      (flattenMatrixLinear (Hs k : Matrix (Fin N) (Fin N) ℂ)) (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ))
      (FX (Hs k)) (FX H) (hFa _) (hFa _) (hFc _) (hFc _) (hFeq _) (hFeq _) T T le_rfl
    have hx : Tendsto (fun k => flattenMatrixLinear (Hs k : Matrix (Fin N) (Fin N) ℂ)) atTop
        (𝓝 (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ))) :=
      ((flattenMatrixLinear (n := Fin N)).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp hH
    have hn : Tendsto (fun k => ‖flattenMatrixLinear (Hs k : Matrix (Fin N) (Fin N) ℂ)-
        flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)‖^2) atTop (𝓝 0) := by
      simpa using (hx.sub (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) atTop
        (𝓝 (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ))))).norm.pow 2
    have he : Tendsto (fun k => ∫ ω, ‖FX (Hs k) T ω-FX H T ω‖^2 ∂P) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) hbnd
      simpa only [mul_zero, zero_mul] using
        (hn.const_mul (4*(d:ℝ))).mul_const
          (Real.exp (finiteDriverPicardRate d d 0 0 (driftLipschitz (n := Fin N) s)
            (diffusionLipschitz (n := Fin N)) T*T))
    exact ((vector_tendstoInMeasure_of_mean_square_tendsto d
      (fun k => FX (Hs k) T) (FX H T)
      (fun k => ((hm (Hs k)).1 T).sub ((hm H).1 T)) he).tendstoInDistribution
      (fun k => ((hFa (Hs k) T).mono (ℱ.le T)).measurable.aemeasurable)).tendsto
  let κ := fun T => (kernelOfContinuousLaw _ (hcont T)).map (decodeState (N := N))
  have hκ T : IsMarkovKernel (κ T) :=
    Kernel.IsMarkovKernel.map _ (continuous_decodeState N).measurable
  have hmap T H : κ T H = P.map (fun ω => hermitianProjectionState (X H T ω)) := by
    rw [Kernel.map_apply _ (continuous_decodeState N).measurable]
    change (P.map (FX H T)).map decodeState = _
    rw [Measure.map_map (continuous_decodeState N).measurable
      (((hFa H T).mono (ℱ.le T)).measurable)]
    congr 1
    funext ω
    exact decodeState_flattenMatrix (X H T ω)
  refine ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hmap,fun T => ?_⟩
  have hc := (ProbabilityMeasure.continuous_map (continuous_decodeState N)).comp (hcont T)
  apply hc.congr
  intro H
  apply Subtype.ext
  change (P.map (FX H T)).map decodeState = _
  rw [Measure.map_map (continuous_decodeState N).measurable
    (((hFa H T).mono (ℱ.le T)).measurable)]
  congr 1
  funext ω
  exact decodeState_flattenMatrix (X H T ω)

end MatrixBougerol.Equation6TransitionKernel
